// ARENA PSP - Fase 3B: Modo Gladiador (1 contra 1, melhor de 5) - Treino vs Bot OU Online ad-hoc
// Controlos: analogico = mover | X = atirar | HOME = sair
// Menu: X = Online (ad-hoc) | O = Treino contra bot | TRIANGULO = cancelar a procura
//
// Como funciona o online: cada PSP controla o SEU lutador e envia posicao/vida/tiros ao outro.
// A PSP com o MAC mais baixo e o "anfitriao": ela controla as rondas, o relogio e o placar.

#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspctrl.h>
#include <pspgu.h>
#include <pspnet.h>
#include <pspnet_adhoc.h>
#include <pspnet_adhocctl.h>
#include <pspwlan.h>
#include <psputility.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

PSP_MODULE_INFO("ArenaPSP", 0, 1, 1);
PSP_MAIN_THREAD_ATTR(THREAD_ATTR_USER | THREAD_ATTR_VFPU);

#define BUF_WIDTH  512
#define SCR_WIDTH  480
#define SCR_HEIGHT 272

#define RGB(r,g,b) (0xFF000000 | ((b) << 16) | ((g) << 8) | (r))

static unsigned int __attribute__((aligned(16))) list[262144];

typedef struct { unsigned int color; short x, y, z; } Vertex;
typedef struct { float x, y, w, h; } Rect;
typedef struct { float x, y, dx, dy; int alive; int owner; } Bullet; // owner: 0 = eu, 1 = adversario
typedef struct {
    float x, y;
    float dirx, diry;
    int hp, cooldown, turn;
    float wx, wy, strafe;
    float px, py, anim;   // posicao anterior e fase da animacao de andar
    int flash;            // pisca quando leva um tiro
} Fighter;

#define MAX_BULLETS     32
#define NUM_WALLS       7
#define GL_HP           6
#define SIZE            16.0f
#define MUZZLE          15.0f   // distancia do centro ate a ponta da arma
#define BULLET_SPEED    5.0f
#define FIRE_COOLDOWN   12
#define WINS_NEEDED     3
#define MAX_ROUNDS      5

enum { ST_MENU, ST_LOBBY, ST_COUNTDOWN, ST_FIGHT, ST_ROUND_END, ST_MATCH_END };

// Arena simetrica: bordas + 3 coberturas
static Rect walls[NUM_WALLS] = {
    {0, 0, 480, 8},
    {0, 264, 480, 8},
    {0, 0, 8, 272},
    {472, 0, 8, 272},
    {110, 70, 16, 70},
    {354, 132, 16, 70},
    {224, 118, 32, 36}
};

static Bullet bullets[MAX_BULLETS];
static Fighter me, foe;   // "me" = eu, "foe" = adversario
static int my_skin = 0, foe_skin = 1;   // personagem de cada um (0 a 4)

// Estado da partida (sempre na perspetiva do ANFITRIAO: A = anfitriao, B = o outro)
static int state, timer;
static int wins_a, wins_b, round_idx, last_winner;   // last_winner: 1 = A, 2 = B
static int results[MAX_ROUNDS];                      // 0 = por jogar, 1 = A ganhou, 2 = B ganhou

// ---------- Rede ----------
#define NET_PORT  0x309
#define NET_MAGIC 0xA7

typedef struct __attribute__((packed)) {
    unsigned char magic;
    unsigned char type;        // 1 = ola (procura), 2 = jogo
    unsigned char epoch;       // muda a cada nova ronda (anfitriao)
    unsigned char state;
    short timer;
    short x, y;                // posicao * 4
    signed char dx, dy;        // direcao * 100
    unsigned char hp;
    unsigned char fire_cnt;    // contador de tiros
    unsigned char wins_a, wins_b;
    unsigned char round_idx;
    unsigned char last_winner;
    unsigned char skin;        // personagem escolhido
    unsigned char results[MAX_ROUNDS];
} NetPacket;

static int net_mode = 0;       // 0 = treino vs bot, 1 = online
static int is_host = 1;        // no treino, eu sou sempre o "A"
static int net_ready = 0;
static int lobby_phase = 0;    // 0 iniciar, 1 ligar, 2 procurar adversario, 9 erro
static int net_error = 0;
static int pdpid = -1;
static unsigned char my_mac[6], peer_mac[6];
static unsigned char bcast[6] = {255, 255, 255, 255, 255, 255};
static int no_packet = 0;

static unsigned char epoch_host = 0;   // so o anfitriao incrementa
static int epoch_seen = -1;            // so o cliente usa
static unsigned char my_fire_cnt = 0;
static unsigned char foe_fire_seen = 0;

// ---------- Callbacks de saida (botao HOME) ----------
static int exit_callback(int arg1, int arg2, void *common) {
    sceKernelExitGame();
    return 0;
}

static int callback_thread(SceSize args, void *argp) {
    int cbid = sceKernelCreateCallback("exit_cb", exit_callback, NULL);
    sceKernelRegisterExitCallback(cbid);
    sceKernelSleepThreadCB();
    return 0;
}

static void setup_callbacks(void) {
    int thid = sceKernelCreateThread("cb_thread", callback_thread, 0x11, 0xFA0, 0, NULL);
    if (thid >= 0) sceKernelStartThread(thid, 0, NULL);
}

// ---------- Graficos ----------
static void init_gu(void) {
    sceGuInit();
    sceGuStart(GU_DIRECT, list);
    sceGuDrawBuffer(GU_PSM_8888, (void *)0, BUF_WIDTH);
    sceGuDispBuffer(SCR_WIDTH, SCR_HEIGHT, (void *)0x88000, BUF_WIDTH);
    sceGuDepthBuffer((void *)0x110000, BUF_WIDTH);
    sceGuOffset(2048 - (SCR_WIDTH / 2), 2048 - (SCR_HEIGHT / 2));
    sceGuViewport(2048, 2048, SCR_WIDTH, SCR_HEIGHT);
    sceGuDepthRange(65535, 0);
    sceGuScissor(0, 0, SCR_WIDTH, SCR_HEIGHT);
    sceGuEnable(GU_SCISSOR_TEST);
    sceGuFinish();
    sceGuSync(0, 0);
    sceDisplayWaitVblankStart();
    sceGuDisplay(GU_TRUE);
}

static void draw_rect(float x, float y, float w, float h, unsigned int color) {
    Vertex *v = (Vertex *)sceGuGetMemory(2 * sizeof(Vertex));
    v[0].color = color; v[0].x = (short)x;       v[0].y = (short)y;       v[0].z = 0;
    v[1].color = color; v[1].x = (short)(x + w); v[1].y = (short)(y + h); v[1].z = 0;
    sceGuDrawArray(GU_SPRITES, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, 2, 0, v);
}

// Simbolos dos botoes (sem texto por enquanto)
static void draw_glyph_x(float x, float y, unsigned int c) {
    for (int k = 0; k < 8; k++) {
        draw_rect(x + k * 4, y + k * 4, 4, 4, c);
        draw_rect(x + 28 - k * 4, y + k * 4, 4, 4, c);
    }
}

static void draw_glyph_o(float x, float y, unsigned int c) {
    draw_rect(x, y, 32, 4, c);
    draw_rect(x, y + 28, 32, 4, c);
    draw_rect(x, y, 4, 32, c);
    draw_rect(x + 28, y, 4, 32, c);
}

// ---------- Personagens (aspeto) ----------
#define NUM_SKINS 5

typedef struct { unsigned int skin, hair, shirt, sleeve, pants, accent; } Skin;

static Skin skins[NUM_SKINS] = {
    //  pele              cabelo            camisola          manga             calcas           detalhe
    { RGB(224,172,132), RGB(50,35,30),    RGB(50,120,220),  RGB(40,95,180),   RGB(40,50,80),   RGB(255,220,60)  }, // 0 azul
    { RGB(150,100,70),  RGB(20,20,25),    RGB(210,60,60),   RGB(170,45,45),   RGB(50,40,40),   RGB(250,250,250) }, // 1 vermelho
    { RGB(240,200,160), RGB(230,200,90),  RGB(70,170,90),   RGB(50,130,70),   RGB(60,60,50),   RGB(250,150,40)  }, // 2 verde
    { RGB(110,75,55),   RGB(100,45,140),  RGB(140,80,200),  RGB(110,60,160),  RGB(35,30,55),   RGB(80,230,230)  }, // 3 roxo
    { RGB(200,150,110), RGB(230,230,235), RGB(240,160,40),  RGB(200,125,30),  RGB(70,55,40),   RGB(60,60,70)    }  // 4 laranja
};

// Desenha um retangulo ROTACIONADO. O centro da peca fica em (cx,cy) + d*fwd + n*side,
// onde d = direcao para a frente e n = direcao para o lado. len corre ao longo de d.
static void draw_oquad(float cx, float cy, float dx, float dy,
                       float fwd, float side, float len, float wid, unsigned int color) {
    float nx = -dy, ny = dx;
    float mx = cx + dx * fwd + nx * side;
    float my = cy + dy * fwd + ny * side;
    float hl = len / 2, hw = wid / 2;
    Vertex *v = (Vertex *)sceGuGetMemory(4 * sizeof(Vertex));
    float px[4] = { mx - dx * hl - nx * hw, mx - dx * hl + nx * hw,
                    mx + dx * hl - nx * hw, mx + dx * hl + nx * hw };
    float py[4] = { my - dy * hl - ny * hw, my - dy * hl + ny * hw,
                    my + dy * hl - ny * hw, my + dy * hl + ny * hw };
    for (int i = 0; i < 4; i++) {
        v[i].color = color;
        v[i].x = (short)px[i];
        v[i].y = (short)py[i];
        v[i].z = 0;
    }
    sceGuDrawArray(GU_TRIANGLE_STRIP, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, 4, 0, v);
}

// Personagem visto de cima: sombra, pernas, mochila, tronco, bracos, arma e cabeca.
static void draw_character(const Fighter *f, int si, float sc) {
    const Skin *s = &skins[si % NUM_SKINS];
    float cx = f->x + SIZE / 2, cy = f->y + SIZE / 2;
    float dx = f->dirx, dy = f->diry;
    float l = sqrtf(dx * dx + dy * dy);
    if (l < 0.01f) { dx = 1; dy = 0; } else { dx /= l; dy /= l; }

    float step = sinf(f->anim) * 2.0f;   // balanco das pernas ao andar
    unsigned int shirt  = f->flash > 0 ? RGB(255, 255, 255) : s->shirt;
    unsigned int sleeve = f->flash > 0 ? RGB(255, 200, 200) : s->sleeve;

    // sombra
    draw_oquad(cx + 1 * sc, cy + 2 * sc, dx, dy, 0, 0, 14 * sc, 16 * sc, RGB(20, 40, 28));
    // pernas
    draw_oquad(cx, cy, dx, dy, (-6 + step) * sc, -3.5f * sc, 5 * sc, 3.5f * sc, s->pants);
    draw_oquad(cx, cy, dx, dy, (-6 - step) * sc,  3.5f * sc, 5 * sc, 3.5f * sc, s->pants);
    // mochila
    draw_oquad(cx, cy, dx, dy, -5.5f * sc, 0, 3 * sc, 8 * sc, s->accent);
    // tronco (camisola)
    draw_oquad(cx, cy, dx, dy, -1 * sc, 0, 8 * sc, 14 * sc, shirt);
    // bracos
    draw_oquad(cx, cy, dx, dy, 5 * sc,  5.5f * sc, 9 * sc, 3 * sc, sleeve);
    draw_oquad(cx, cy, dx, dy, 4 * sc, -5.5f * sc, 8 * sc, 3 * sc, sleeve);
    // maos
    draw_oquad(cx, cy, dx, dy, 9.5f * sc,  5.5f * sc, 2.5f * sc, 3 * sc, s->skin);
    draw_oquad(cx, cy, dx, dy, 8.5f * sc, -5.5f * sc, 2.5f * sc, 3 * sc, s->skin);
    // arma
    draw_oquad(cx, cy, dx, dy, 11 * sc, 2.5f * sc, 11 * sc, 2 * sc, RGB(55, 55, 62));
    // cabeca
    draw_oquad(cx, cy, dx, dy, -0.5f * sc, 0, 8 * sc, 8 * sc, s->skin);
    // cabelo (parte de tras da cabeca)
    draw_oquad(cx, cy, dx, dy, -2.5f * sc, 0, 5 * sc, 8 * sc, s->hair);
    // faixa na cabeca
    draw_oquad(cx, cy, dx, dy, 0.8f * sc, 0, 1.5f * sc, 8 * sc, s->accent);
}

static void update_anim(Fighter *f) {
    float mx = f->x - f->px, my = f->y - f->py;
    if (mx * mx + my * my > 0.04f) f->anim += 0.4f;
    f->px = f->x; f->py = f->y;
    if (f->flash > 0) f->flash--;
}

// ---------- Logica ----------
static int hits_wall(float x, float y, float size) {
    for (int i = 0; i < NUM_WALLS; i++) {
        Rect *w = &walls[i];
        if (x < w->x + w->w && x + size > w->x && y < w->y + w->h && y + size > w->y)
            return 1;
    }
    return 0;
}

static void spawn_bullet(float x, float y, float dx, float dy, int owner) {
    for (int i = 0; i < MAX_BULLETS; i++) {
        if (!bullets[i].alive) {
            bullets[i].x = x; bullets[i].y = y;
            bullets[i].dx = dx; bullets[i].dy = dy;
            bullets[i].owner = owner;
            bullets[i].alive = 1;
            return;
        }
    }
}

static void reset_fighter(Fighter *f, float x, float y, float dirx) {
    f->x = x; f->y = y;
    f->dirx = dirx; f->diry = 0;
    f->hp = GL_HP;
    f->cooldown = 30;
    f->turn = 0;
    f->wx = 0; f->wy = 0;
    f->strafe = (rand() % 2) ? 1.0f : -1.0f;
    f->px = x; f->py = y; f->anim = 0; f->flash = 0;
}

// Move um lutador com colisao. Devolve 1 se bateu numa parede.
static int move_fighter(Fighter *f, float mx, float my, float speed) {
    int blocked = 0;
    float nx = f->x + mx * speed;
    float ny = f->y + my * speed;
    if (!hits_wall(nx, f->y, SIZE)) f->x = nx; else blocked = 1;
    if (!hits_wall(f->x, ny, SIZE)) f->y = ny; else blocked = 1;
    return blocked;
}

static void fire(Fighter *f, int owner) {
    spawn_bullet(f->x + SIZE / 2 + f->dirx * MUZZLE, f->y + SIZE / 2 + f->diry * MUZZLE,
                 f->dirx * BULLET_SPEED, f->diry * BULLET_SPEED, owner);
    f->cooldown = FIRE_COOLDOWN;
    my_fire_cnt++;
}

// Inteligencia do bot: aponta ao jogador, aproxima-se, desvia e atira.
static void bot_think(Fighter *bt, const Fighter *target) {
    float dx = target->x - bt->x, dy = target->y - bt->y;
    float dist = sqrtf(dx * dx + dy * dy);
    if (dist < 1) dist = 1;

    if (bt->cooldown > 0) bt->cooldown--;

    bt->dirx = dx / dist;
    bt->diry = dy / dist;

    float mx, my;
    if (dist > 150) {
        mx = dx / dist; my = dy / dist;
    } else if (dist < 70) {
        mx = -dx / dist; my = -dy / dist;
    } else {
        mx = -dy / dist * bt->strafe;
        my =  dx / dist * bt->strafe;
    }

    if (bt->cooldown == 0 && dist < 240) {
        float ang = atan2f(dy, dx) + ((rand() % 100) - 50) / 800.0f;
        spawn_bullet(bt->x + SIZE / 2 + cosf(ang) * MUZZLE, bt->y + SIZE / 2 + sinf(ang) * MUZZLE,
                     cosf(ang) * BULLET_SPEED, sinf(ang) * BULLET_SPEED, 1);
        bt->cooldown = 26 + rand() % 18;
    }

    if (move_fighter(bt, mx, my, 1.5f)) bt->strafe = -bt->strafe;
}

// Poe os dois lutadores nas posicoes iniciais (anfitriao a esquerda, o outro a direita)
static void reset_for_round(void) {
    for (int i = 0; i < MAX_BULLETS; i++) bullets[i].alive = 0;
    if (is_host) {
        reset_fighter(&me, 40, 130, 1);
        reset_fighter(&foe, 428, 130, -1);
    } else {
        reset_fighter(&me, 428, 130, -1);
        reset_fighter(&foe, 40, 130, 1);
    }
}

static void start_round(void) {
    epoch_host++;
    reset_for_round();
    state = ST_COUNTDOWN;
    timer = 120;
}

static void new_match(void) {
    wins_a = 0; wins_b = 0; round_idx = 0; last_winner = 0;
    for (int i = 0; i < MAX_ROUNDS; i++) results[i] = 0;
    start_round();
}

// ---------- Funcoes de rede ----------
static int net_start(void) {
    if (net_ready) return 0;
    sceUtilityLoadNetModule(PSP_NET_MODULE_COMMON);
    sceUtilityLoadNetModule(PSP_NET_MODULE_ADHOC);
    if (sceNetInit(0x20000, 0x20, 0x1000, 0x20, 0x1000) < 0) return -1;
    if (sceNetAdhocInit() < 0) return -2;
    struct productStruct product;
    memset(&product, 0, sizeof(product));
    memcpy(product.product, "ULUS10000", 9);
    if (sceNetAdhocctlInit(0x2000, 0x20, &product) < 0) return -3;
    if (sceNetAdhocctlConnect("ARENA") < 0) return -4;
    net_ready = 1;
    return 0;
}

static int net_connected(void) {
    int st = 0;
    sceNetAdhocctlGetState(&st);
    return st == 1;
}

static void build_packet(NetPacket *p, int type) {
    memset(p, 0, sizeof(*p));
    p->magic = NET_MAGIC;
    p->type = (unsigned char)type;
    p->epoch = epoch_host;
    p->state = (unsigned char)state;
    p->timer = (short)timer;
    p->x = (short)(me.x * 4);
    p->y = (short)(me.y * 4);
    p->dx = (signed char)(me.dirx * 100);
    p->dy = (signed char)(me.diry * 100);
    p->hp = (unsigned char)(me.hp > 0 ? me.hp : 0);
    p->fire_cnt = my_fire_cnt;
    p->wins_a = (unsigned char)wins_a;
    p->wins_b = (unsigned char)wins_b;
    p->round_idx = (unsigned char)round_idx;
    p->last_winner = (unsigned char)last_winner;
    p->skin = (unsigned char)my_skin;
    for (int i = 0; i < MAX_ROUNDS; i++) p->results[i] = (unsigned char)results[i];
}

static void net_send(NetPacket *p) {
    if (pdpid < 0) return;
    sceNetAdhocPdpSend(pdpid, bcast, NET_PORT, p, sizeof(NetPacket), 0, 1);
}

// Devolve 1 se recebeu um pacote valido de OUTRA consola
static int net_recv(NetPacket *p, unsigned char *src) {
    if (pdpid < 0) return 0;
    unsigned short port = 0;
    int len = sizeof(NetPacket);
    int r = sceNetAdhocPdpRecv(pdpid, src, &port, p, &len, 0, 1);
    if (r < 0) return 0;
    if (len < (int)sizeof(NetPacket)) return 0;
    if (p->magic != NET_MAGIC) return 0;
    if (memcmp(src, my_mac, 6) == 0) return 0;
    return 1;
}

static void apply_packet(const NetPacket *p) {
    // O cliente copia o estado da partida que vem do anfitriao
    if (!is_host && p->type == 2) {
        if (p->epoch != epoch_seen) {
            epoch_seen = p->epoch;
            reset_for_round();
        }
        state = p->state;
        timer = p->timer;
        round_idx = p->round_idx;
        wins_a = p->wins_a;
        wins_b = p->wins_b;
        last_winner = p->last_winner;
        for (int i = 0; i < MAX_ROUNDS; i++) results[i] = p->results[i];
    }

    // O adversario controla a sua propria posicao e vida
    foe.x = p->x / 4.0f;
    foe.y = p->y / 4.0f;
    foe.dirx = p->dx / 100.0f;
    foe.diry = p->dy / 100.0f;
    if (p->hp < foe.hp) foe.flash = 6;
    foe.hp = p->hp;
    if (p->skin < NUM_SKINS) foe_skin = p->skin;

    // Tiros do adversario
    unsigned char n = (unsigned char)(p->fire_cnt - foe_fire_seen);
    if (n > 0) {
        if (state == ST_FIGHT && n <= 3) {
            for (int k = 0; k < n; k++)
                spawn_bullet(foe.x + SIZE / 2 + foe.dirx * MUZZLE, foe.y + SIZE / 2 + foe.diry * MUZZLE,
                             foe.dirx * BULLET_SPEED, foe.diry * BULLET_SPEED, 1);
        }
        foe_fire_seen = p->fire_cnt;
    }
}

// Cor de uma ronda na minha perspetiva
static unsigned int round_color(int r) {
    int mine = is_host ? 1 : 2;
    if (r == 0) return RGB(90, 90, 90);
    return (r == mine) ? RGB(80, 220, 80) : RGB(230, 70, 70);
}

int main(void) {
    setup_callbacks();
    init_gu();

    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);

    state = ST_MENU;
    reset_fighter(&me, 40, 130, 1);
    reset_fighter(&foe, 428, 130, -1);

    unsigned int prev = 0;
    int frame = 0;
    Fighter pv;                       // personagem de pre-visualizacao no menu
    memset(&pv, 0, sizeof(pv));

    while (1) {
        SceCtrlData pad;
        sceCtrlPeekBufferPositive(&pad, 1);
        unsigned int pressed = pad.Buttons & ~prev;
        prev = pad.Buttons;
        frame++;

        // ================= ATUALIZACAO =================
        if (state == ST_MENU) {
            // L / R: escolher personagem
            if (pressed & PSP_CTRL_LTRIGGER) my_skin = (my_skin + NUM_SKINS - 1) % NUM_SKINS;
            if (pressed & PSP_CTRL_RTRIGGER) my_skin = (my_skin + 1) % NUM_SKINS;

            if (pressed & PSP_CTRL_CROSS) {
                net_mode = 1; lobby_phase = 0; state = ST_LOBBY;
            } else if (pressed & PSP_CTRL_CIRCLE) {
                net_mode = 0; is_host = 1;
                foe_skin = (my_skin + 1 + rand() % (NUM_SKINS - 1)) % NUM_SKINS;  // bot com outro personagem
                new_match();
            }

        } else if (state == ST_LOBBY) {
            if (pressed & PSP_CTRL_TRIANGLE) {
                net_mode = 0; state = ST_MENU;
            } else if (lobby_phase == 0) {
                int r = net_start();
                if (r < 0) { net_error = -r; lobby_phase = 9; timer = 180; }
                else lobby_phase = (pdpid >= 0) ? 2 : 1;

            } else if (lobby_phase == 1) {
                if (net_connected()) {
                    sceWlanGetEtherAddr(my_mac);
                    pdpid = sceNetAdhocPdpCreate(my_mac, NET_PORT, 0x2000, 0);
                    if (pdpid < 0) { net_error = 5; lobby_phase = 9; timer = 180; }
                    else lobby_phase = 2;
                }

            } else if (lobby_phase == 2) {
                if (frame % 6 == 0) {
                    NetPacket hello;
                    build_packet(&hello, 1);
                    net_send(&hello);
                }
                NetPacket p;
                unsigned char src[6];
                if (net_recv(&p, src)) {
                    memcpy(peer_mac, src, 6);
                    is_host = (memcmp(my_mac, peer_mac, 6) < 0) ? 1 : 0;
                    my_fire_cnt = 0;
                    foe_fire_seen = p.fire_cnt;
                    epoch_seen = -1;
                    no_packet = 0;
                    net_mode = 1;
                    new_match();
                    apply_packet(&p);
                }

            } else { // erro
                if (--timer <= 0) { net_mode = 0; state = ST_MENU; }
            }

        } else {
            int in_game = 1;

            // --- receber dados do adversario ---
            if (net_mode) {
                NetPacket p;
                unsigned char src[6];
                int got = 0;
                for (int k = 0; k < 8; k++) {
                    if (!net_recv(&p, src)) break;
                    got = 1;
                    apply_packet(&p);
                }
                if (got) no_packet = 0;
                else if (++no_packet > 300) {     // ~5 segundos sem sinal
                    net_mode = 0;
                    state = ST_MENU;
                    in_game = 0;
                }
            }

            if (in_game) {
                int control = (!net_mode || is_host); // quem controla o relogio e as rondas

                if (state == ST_COUNTDOWN) {
                    if (control && --timer <= 0) state = ST_FIGHT;

                } else if (state == ST_FIGHT) {
                    // --- eu ---
                    float ax = (pad.Lx - 128) / 128.0f;
                    float ay = (pad.Ly - 128) / 128.0f;
                    if (fabsf(ax) < 0.2f) ax = 0;
                    if (fabsf(ay) < 0.2f) ay = 0;

                    if (ax != 0 || ay != 0) {
                        float len = sqrtf(ax * ax + ay * ay);
                        me.dirx = ax / len;
                        me.diry = ay / len;
                    }
                    move_fighter(&me, ax, ay, 2.0f);

                    if (me.cooldown > 0) me.cooldown--;
                    if ((pad.Buttons & PSP_CTRL_CROSS) && me.cooldown == 0) fire(&me, 0);

                    // --- adversario: bot no treino; no online vem da rede ---
                    if (!net_mode) bot_think(&foe, &me);

                    // --- balas ---
                    for (int i = 0; i < MAX_BULLETS; i++) {
                        Bullet *b = &bullets[i];
                        if (!b->alive) continue;
                        b->x += b->dx;
                        b->y += b->dy;
                        if (hits_wall(b->x - 1, b->y - 1, 3)) { b->alive = 0; continue; }

                        Fighter *target = (b->owner == 0) ? &foe : &me;
                        if (b->x > target->x && b->x < target->x + SIZE &&
                            b->y > target->y && b->y < target->y + SIZE) {
                            b->alive = 0;
                            // online: cada consola so tira vida a si propria
                            if (!(net_mode && b->owner == 0)) { target->hp--; target->flash = 6; }
                        }
                    }

                    // --- fim da ronda? (so quem controla decide) ---
                    if (control) {
                        if (me.hp <= 0 && foe.hp <= 0) {
                            start_round();                  // empate: repete a ronda
                        } else if (me.hp <= 0 || foe.hp <= 0) {
                            last_winner = (me.hp > 0) ? 1 : 2;   // eu sou o A
                            results[round_idx] = last_winner;
                            if (last_winner == 1) wins_a++; else wins_b++;
                            state = ST_ROUND_END;
                            timer = 120;
                        }
                    }

                } else if (state == ST_ROUND_END) {
                    if (control && --timer <= 0) {
                        if (wins_a >= WINS_NEEDED || wins_b >= WINS_NEEDED) {
                            state = ST_MATCH_END;
                            timer = 240;
                        } else {
                            round_idx++;
                            start_round();
                        }
                    }

                } else { // ST_MATCH_END
                    if (control && --timer <= 0) new_match();
                }

                update_anim(&me);
                update_anim(&foe);

                // --- enviar o meu estado ---
                if (net_mode) {
                    NetPacket sp;
                    build_packet(&sp, 2);
                    net_send(&sp);
                }
            }
        }

        // ================= DESENHO =================
        sceGuStart(GU_DIRECT, list);

        if (state == ST_MENU) {
            sceGuClearColor(RGB(20, 24, 40));
            sceGuClear(GU_COLOR_BUFFER_BIT);

            // Pre-visualizacao do personagem escolhido (L / R para trocar)
            pv.x = 240 - SIZE / 2; pv.y = 28 - SIZE / 2;
            pv.dirx = 0; pv.diry = 1;
            pv.anim = frame * 0.12f;
            draw_character(&pv, my_skin, 1.5f);
            for (int k = 0; k < NUM_SKINS; k++) {
                float sz = (k == my_skin) ? 12 : 8;
                draw_rect(200 + k * 16 + (12 - sz) / 2, 54 + (12 - sz) / 2, sz, sz, skins[k].shirt);
            }

            // Caixa ONLINE (X): dois azuis ligados
            draw_rect(50, 70, 170, 100, RGB(40, 90, 160));
            draw_rect(80, 108, 24, 24, RGB(60, 160, 255));
            draw_rect(166, 108, 24, 24, RGB(60, 160, 255));
            draw_rect(106, 118, 58, 4, RGB(255, 220, 60));
            draw_glyph_x(119, 190, RGB(120, 180, 255));

            // Caixa TREINO (O): azul contra vermelho
            draw_rect(260, 70, 170, 100, RGB(90, 50, 50));
            draw_rect(290, 108, 24, 24, RGB(60, 160, 255));
            draw_rect(376, 108, 24, 24, RGB(220, 50, 50));
            draw_glyph_o(329, 190, RGB(255, 150, 150));

        } else if (state == ST_LOBBY) {
            sceGuClearColor(RGB(20, 24, 40));
            sceGuClear(GU_COLOR_BUFFER_BIT);

            if (lobby_phase == 9) {
                // erro: tantas barras vermelhas quanto o numero do erro
                for (int e = 0; e < net_error; e++)
                    draw_rect(200 + e * 14, 120, 10, 30, RGB(230, 50, 50));
            } else {
                int blink = (frame / 20) % 2;
                if (lobby_phase < 2) {
                    // a ligar: barra amarela a piscar
                    if (blink) draw_rect(190, 128, 100, 16, RGB(255, 200, 40));
                } else {
                    // a procurar: eu (azul) e um quadrado cinza a piscar
                    draw_rect(190, 122, 28, 28, RGB(60, 160, 255));
                    draw_rect(262, 122, 28, 28, blink ? RGB(160, 160, 160) : RGB(60, 60, 70));
                }
            }

        } else {
            sceGuClearColor(RGB(30, 60, 40));
            sceGuClear(GU_COLOR_BUFFER_BIT);

            for (int i = 0; i < NUM_WALLS; i++)
                draw_rect(walls[i].x, walls[i].y, walls[i].w, walls[i].h, RGB(110, 110, 120));

            if (foe.hp > 0) draw_character(&foe, foe_skin, 1.0f);
            if (me.hp > 0)  draw_character(&me, my_skin, 1.0f);

            for (int i = 0; i < MAX_BULLETS; i++) {
                if (!bullets[i].alive) continue;
                unsigned int c = bullets[i].owner == 0 ? RGB(255, 230, 80) : RGB(255, 140, 40);
                draw_rect(bullets[i].x - 1, bullets[i].y - 1, 3, 3, c);
            }

            // HUD: minha vida (verde, esquerda) e do adversario (vermelho, direita)
            for (int s = 0; s < me.hp; s++)
                draw_rect(14 + s * 12, 14, 10, 8, RGB(80, 220, 80));
            for (int s = 0; s < foe.hp; s++)
                draw_rect(466 - (s + 1) * 12 + 2, 14, 10, 8, RGB(230, 70, 70));

            // HUD: rondas (cinza = por jogar, verde = ganhei, vermelho = perdi)
            for (int r = 0; r < MAX_ROUNDS; r++)
                draw_rect(205 + r * 14, 12, 10, 10, round_color(results[r]));

            int my_wins = is_host ? wins_a : wins_b;
            int mine = is_host ? 1 : 2;

            if (state == ST_COUNTDOWN) {
                float w = (float)timer;
                if (w < 0) w = 0;
                draw_rect(240 - w / 2, 60, w, 6, RGB(255, 255, 255));
            } else if (state == ST_ROUND_END) {
                draw_rect(225, 121, 30, 30, last_winner == mine ? RGB(80, 220, 80) : RGB(230, 70, 70));
            } else if (state == ST_MATCH_END) {
                draw_rect(0, 110, 480, 52, my_wins >= WINS_NEEDED ? RGB(60, 190, 70) : RGB(200, 50, 50));
            }
        }

        sceGuFinish();
        sceGuSync(0, 0);
        sceDisplayWaitVblankStart();
        sceGuSwapBuffers();
    }

    return 0;
}
