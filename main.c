// ARENA PSP - Fase 4C: Cenario 3D realista (ilha mediterranea, texturas) + Gladiador (1 contra 1) - Treino vs Bot OU Online ad-hoc
// Controlos: analogico = mover | X = atirar | HOME = sair
// Menu: X = Online (ad-hoc) | O = Treino contra bot | TRIANGULO = cancelar a procura
//
// Como funciona o online: cada PSP controla o SEU lutador e envia posicao/vida/tiros ao outro.
// A PSP com o MAC mais baixo e o "anfitriao": ela controla as rondas, o relogio e o placar.

#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspctrl.h>
#include <pspgu.h>
#include <pspgum.h>
#include <psputils.h>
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
#define NUM_WALLS       13
#define GL_HP           6
#define SIZE            16.0f
#define MUZZLE          15.0f   // distancia do centro ate a ponta da arma
#define BULLET_SPEED    5.0f
#define FIRE_COOLDOWN   12
#define WINS_NEEDED     3
#define MAX_ROUNDS      5

enum { ST_MENU, ST_LOBBY, ST_COUNTDOWN, ST_FIGHT, ST_ROUND_END, ST_MATCH_END };

// Arena: bordas (0-3), vila central (4), 4 sebes (5-8), 2 ruinas (9-10), 2 pilhas de caixotes (11-12)
static Rect walls[NUM_WALLS] = {
    {0, 0, 480, 8},
    {0, 264, 480, 8},
    {0, 0, 8, 272},
    {472, 0, 8, 272},
    {200, 108, 80, 56},     // vila
    {96, 44, 12, 84},       // sebe
    {372, 144, 12, 84},     // sebe
    {96, 128, 48, 12},      // sebe
    {336, 132, 48, 12},     // sebe
    {180, 40, 40, 12},      // ruina
    {260, 220, 40, 12},     // ruina
    {60, 200, 20, 20},      // caixotes
    {400, 52, 20, 20}       // caixotes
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
    sceGuDepthFunc(GU_GEQUAL);       // necessario para o 3D
    sceGuShadeModel(GU_SMOOTH);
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

// =====================================================================
// ---------- Cenario 3D realista: ilha mediterranea ----------
// Texturas geradas por codigo (relva, rocha, madeira, telhas, reboco...),
// terreno com relevo suave, agua com profundidade, luz do sol, nevoa,
// ceu em gradiente e camera cinematografica.
// Coordenadas do mundo: x = x do jogo, z = y do jogo, y = altura.
// =====================================================================
#define RGBA(r,g,b,a) (((unsigned int)(a) << 24) | ((unsigned int)(b) << 16) | ((unsigned int)(g) << 8) | (unsigned int)(r))
#define V3_TYPE   (GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D)
#define TV_TYPE   (GU_TEXTURE_32BITF | GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D)
#define DYN_MAX   4200
#define HAZE_R    176
#define HAZE_G    208
#define HAZE_B    226
#define FOG_COL   RGB(HAZE_R, HAZE_G, HAZE_B)
#define ARENA_H   7.0f

typedef struct { unsigned int color; float x, y, z; } V3;                 // vertice sem textura
typedef struct { float u, v; unsigned int color; float x, y, z; } TV;     // vertice com textura
typedef struct { V3 *v; int n, cap; } Sink;
typedef struct { TV *v; int n, cap; } TSink;

enum { TX_DETAIL, TX_ROCK, TX_WOOD, TX_ROOF, TX_PLASTER, TX_LEAF, TX_BARK, TX_STONE, TX_WATER, TX_COUNT };

static int g_emit = 0;                 // 1 = sem sombreamento (luzes, tiros)
static unsigned int rs = 12345;
static float cam_x = 240, cam_z = 136, cam_d = 380, cam_p = 55;

// ---------- Matematica e ruido ----------
static float clampf(float x, float a, float b) { return x < a ? a : (x > b ? b : x); }
static float sstep(float a, float b, float x) {
    float t = clampf((x - a) / (b - a), 0.0f, 1.0f);
    return t * t * (3.0f - 2.0f * t);
}
static float mixf(float a, float b, float t) { return a + (b - a) * t; }

static float rnd(void) {
    rs = rs * 1664525u + 1013904223u;
    return ((rs >> 8) & 0xFFFF) / 65535.0f;
}

static float lat(int x, int y, int seed) {
    unsigned int h = (unsigned int)x * 374761393u + (unsigned int)y * 668265263u + (unsigned int)seed * 2246822519u;
    h = (h ^ (h >> 13)) * 1274126177u;
    h ^= (h >> 16);
    return (h & 0xFFFF) / 65535.0f;
}

// Ruido de valor que se repete (para texturas que encaixam sem costuras)
static float vnt(float x, float y, int px, int py, int seed) {
    float fx0 = floorf(x), fy0 = floorf(y);
    int xi = (int)fx0, yi = (int)fy0;
    float fx = x - fx0, fy = y - fy0;
    float sx = fx * fx * (3.0f - 2.0f * fx), sy = fy * fy * (3.0f - 2.0f * fy);
    int x0 = xi % px; if (x0 < 0) x0 += px;
    int y0 = yi % py; if (y0 < 0) y0 += py;
    int x1 = (x0 + 1) % px, y1 = (y0 + 1) % py;
    float a = lat(x0, y0, seed), b = lat(x1, y0, seed), c = lat(x0, y1, seed), d = lat(x1, y1, seed);
    return a + (b - a) * sx + (c - a) * sy + (a - b - c + d) * sx * sy;
}

static float fbmt(float u, float v, int px, int py, int oct, int seed) {
    float sum = 0, amp = 0.5f, norm = 0;
    for (int o = 0; o < oct; o++) {
        sum += amp * vnt(u * px, v * py, px, py, seed + o * 31);
        norm += amp; amp *= 0.5f; px *= 2; py *= 2;
    }
    return sum / norm;
}

// Ruido normal (sem repeticao) para o terreno
static float vn(float x, float y, int seed) {
    float fx0 = floorf(x), fy0 = floorf(y);
    int xi = (int)fx0, yi = (int)fy0;
    float fx = x - fx0, fy = y - fy0;
    float sx = fx * fx * (3.0f - 2.0f * fx), sy = fy * fy * (3.0f - 2.0f * fy);
    float a = lat(xi, yi, seed), b = lat(xi + 1, yi, seed), c = lat(xi, yi + 1, seed), d = lat(xi + 1, yi + 1, seed);
    return a + (b - a) * sx + (c - a) * sy + (a - b - c + d) * sx * sy;
}

static float fbm2(float x, float y, int oct, int seed) {
    float sum = 0, amp = 0.5f, norm = 0, f = 1.0f;
    for (int o = 0; o < oct; o++) {
        sum += amp * vn(x * f, y * f, seed + o * 17);
        norm += amp; amp *= 0.5f; f *= 2.0f;
    }
    return sum / norm;
}

// ---------- Cores ----------
static unsigned int colf(float r, float g, float b) {
    int ri = (int)clampf(r, 0, 255), gi = (int)clampf(g, 0, 255), bi = (int)clampf(b, 0, 255);
    return RGB(ri, gi, bi);
}
static unsigned int mulc(unsigned int c, float f) {
    return colf((c & 0xFF) * f, ((c >> 8) & 0xFF) * f, ((c >> 16) & 0xFF) * f);
}

// ---------- Texturas procedurais (tons de cinzento; a cor vem do vertice) ----------
#define TW 128
#define TEX_PX (TW * TW + (TW / 2) * (TW / 2) + (TW / 4) * (TW / 4) + (TW / 8) * (TW / 8) + (TW / 16) * (TW / 16))
static unsigned int tex_mem[TX_COUNT][TEX_PX] __attribute__((aligned(64)));
static const int tex_off[5] = { 0, 16384, 20480, 21504, 21760 };

static float tex_lum(int t, int ix, int iy) {
    float u = (ix + 0.5f) / TW, v = (iy + 0.5f) / TW;
    float l = 0.8f;
    switch (t) {
    case TX_DETAIL: {
        float n = 0.55f * fbmt(u, v, 4, 4, 4, 11) + 0.45f * fbmt(u, v, 16, 16, 3, 23);
        l = 0.58f + 0.42f * clampf((n - 0.25f) / 0.5f, 0, 1);
        l *= 0.93f + 0.14f * lat(ix, iy, 5);
        break; }
    case TX_ROCK: {
        float n = fbmt(u, v, 4, 4, 4, 31);
        float r = fbmt(u, v, 5, 5, 3, 37);
        float ridge = 1.0f - fabsf(2.0f * r - 1.0f);
        float crack = sstep(0.88f, 0.98f, ridge);
        float band = 0.5f + 0.5f * sinf((v + n * 0.2f) * 6.2832f * 4.0f);
        l = (0.50f + 0.50f * n) * (0.86f + 0.14f * band) * (1.0f - 0.55f * crack);
        l *= 0.92f + 0.16f * lat(ix, iy, 41);
        break; }
    case TX_WOOD: {
        float pf = u * 4.0f; int pi = (int)pf; float pu = pf - pi;
        float ph = lat(pi, 0, 51) * 6.2832f;
        float warp = fbmt(u, v, 4, 2, 3, 53);
        float grain = 0.5f + 0.5f * sinf(v * 6.2832f * 10.0f + ph + warp * 5.0f);
        l = (0.60f + 0.32f * grain) * (0.88f + 0.18f * lat(pi, 1, 57));
        if (pu < 0.045f || pu > 0.955f) l *= 0.45f;
        l *= 0.94f + 0.12f * lat(ix, iy, 59);
        break; }
    case TX_ROOF: {
        float rv = v * 8.0f; int row = (int)rv; float cv = rv - row;
        float cu = u * 8.0f + ((row & 1) ? 0.5f : 0.0f);
        int col = (int)floorf(cu); float fu = cu - col;
        float tilev = 0.82f + 0.28f * lat(row, col & 7, 61);
        float curve = 0.80f + 0.26f * sinf(fu * 3.14159f);
        float sh = cv > 0.78f ? 1.0f - (cv - 0.78f) * 2.8f : 1.0f;
        float edge = (fu < 0.05f || fu > 0.95f) ? 0.78f : 1.0f;
        l = tilev * curve * sh * edge * 0.96f;
        break; }
    case TX_PLASTER: {
        float n = fbmt(u, v, 4, 4, 4, 71);
        float st = fbmt(u, v, 10, 2, 2, 73);
        l = 0.95f - 0.18f * n - 0.10f * st * st;
        l *= 0.95f + 0.08f * lat(ix, iy, 77);
        break; }
    case TX_LEAF: {
        float n1 = fbmt(u, v, 8, 8, 4, 81);
        float blob = clampf((n1 - 0.32f) / 0.36f, 0, 1);
        float sp = fbmt(u, v, 32, 32, 2, 83);
        l = 0.30f + 0.70f * blob * (0.65f + 0.55f * sp);
        break; }
    case TX_BARK: {
        float n = fbmt(u, v, 6, 2, 4, 91);
        float g = sstep(0.40f, 0.62f, n);
        l = 0.38f + 0.60f * g;
        l *= 0.90f + 0.20f * lat(ix, iy, 93);
        break; }
    case TX_STONE: {
        float fu = u * 4.0f, fv = v * 4.0f; int cu = (int)fu, cv = (int)fv;
        float pu = fu - cu, pv = fv - cv;
        float slab = 0.76f + 0.24f * lat(cu, cv, 101);
        float n = fbmt(u, v, 8, 8, 3, 103);
        l = slab * (0.82f + 0.22f * n);
        if (pu < 0.05f || pu > 0.95f || pv < 0.05f || pv > 0.95f) l *= 0.50f;
        break; }
    case TX_WATER: {
        float a = fbmt(u, v, 6, 6, 3, 111), b = fbmt(u, v, 9, 9, 3, 113);
        float c1 = 1.0f - fabsf(2.0f * a - 1.0f), c2 = 1.0f - fabsf(2.0f * b - 1.0f);
        float c = c1 * c2; c = c * c;
        l = 0.62f + 0.55f * c;
        break; }
    }
    return clampf(l, 0.0f, 1.0f);
}

static void gen_textures(void) {
    for (int t = 0; t < TX_COUNT; t++) {
        unsigned int *p = tex_mem[t];
        for (int y = 0; y < TW; y++)
            for (int x = 0; x < TW; x++) {
                int v = (int)(tex_lum(t, x, y) * 255.0f + 0.5f);
                p[y * TW + x] = 0xFF000000u | (v << 16) | (v << 8) | v;
            }
        int w = TW;
        unsigned int *src = p, *dst = p + TW * TW;
        for (int l = 1; l < 5; l++) {
            int nw = w / 2;
            for (int y = 0; y < nw; y++)
                for (int x = 0; x < nw; x++) {
                    int s = (src[(2 * y) * w + 2 * x] & 0xFF) + (src[(2 * y) * w + 2 * x + 1] & 0xFF) +
                            (src[(2 * y + 1) * w + 2 * x] & 0xFF) + (src[(2 * y + 1) * w + 2 * x + 1] & 0xFF);
                    int v = s / 4;
                    dst[y * nw + x] = 0xFF000000u | (v << 16) | (v << 8) | v;
                }
            src = dst; dst += nw * nw; w = nw;
        }
    }
    sceKernelDcacheWritebackAll();
}

static void bind_tex(int t) {
    sceGuTexMode(GU_PSM_8888, 4, 0, 0);
    for (int l = 0; l < 5; l++)
        sceGuTexImage(l, TW >> l, TW >> l, TW >> l, tex_mem[t] + tex_off[l]);
    sceGuTexFunc(GU_TFX_MODULATE, GU_TCC_RGB);
    sceGuTexFilter(GU_LINEAR_MIPMAP_LINEAR, GU_LINEAR);
    sceGuTexWrap(GU_REPEAT, GU_REPEAT);
    sceGuTexLevelMode(GU_TEXTURE_AUTO, 0.0f);
}

// ---------- Luz e emissao de triangulos ----------
static float sun_light(float nx, float ny, float nz) {
    if (g_emit) return 1.15f;
    float d = nx * -0.45f + ny * 0.80f + nz * 0.40f;
    if (d < 0) d = 0;
    return 0.52f + 0.62f * d + 0.10f * ny;
}
static float face_light(float nx, float ny, float nz) { return sun_light(nx, ny, nz); }

static TV  buf_dt[26500], buf_rk[14000], buf_wd[6000], buf_rf[8000];
static TV  buf_pl[10000], buf_lf[26000], buf_bk[9000], buf_st[8000], buf_wt[16000];
static TSink S[TX_COUNT];
static int overflow = 0;
static int world_ready = 0;

static void tvx(TSink *s, float u, float v, unsigned int c, float x, float y, float z) {
    if (s->n >= s->cap) { overflow++; return; }
    TV *o = &s->v[s->n++];
    o->u = u; o->v = v; o->color = c; o->x = x; o->y = y; o->z = z;
}

// Triangulo texturado; UV pelo eixo dominante da face; sombreamento plano
static void tri_w(int tx, unsigned int col, float ts, float ao, const float *hint,
                  const float *a, const float *b, const float *c) {
    float ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2];
    float vx = c[0] - a[0], vy = c[1] - a[1], vz = c[2] - a[2];
    float nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
    float l = sqrtf(nx * nx + ny * ny + nz * nz);
    if (l < 1e-6f) return;
    nx /= l; ny /= l; nz /= l;
    if (hint) {
        float tx0 = (a[0] + b[0] + c[0]) / 3.0f - hint[0];
        float ty0 = (a[1] + b[1] + c[1]) / 3.0f - hint[1];
        float tz0 = (a[2] + b[2] + c[2]) / 3.0f - hint[2];
        if (nx * tx0 + ny * ty0 + nz * tz0 < 0) { nx = -nx; ny = -ny; nz = -nz; }
    } else if (ny < 0) { nx = -nx; ny = -ny; nz = -nz; }
    float lit = sun_light(nx, ny, nz);
    int mode = (fabsf(ny) > 0.6f) ? 0 : (fabsf(nx) > fabsf(nz) ? 1 : 2);
    const float *p[3] = { a, b, c };
    float miny = a[1]; if (b[1] < miny) miny = b[1]; if (c[1] < miny) miny = c[1];
    for (int i = 0; i < 3; i++) {
        float u, v;
        if (mode == 0)      { u = p[i][0] / ts; v = p[i][2] / ts; }
        else if (mode == 1) { u = p[i][2] / ts; v = p[i][1] / ts; }
        else                { u = p[i][0] / ts; v = p[i][1] / ts; }
        float k = lit;
        if (ao > 0 && mode != 0 && p[i][1] <= miny + 0.01f) k *= (1.0f - ao);
        tvx(&S[tx], u, v, mulc(col, k), p[i][0], p[i][1], p[i][2]);
    }
}

static void quad_w(int tx, unsigned int col, float ts, float ao, const float *hint,
                   const float *a, const float *b, const float *c, const float *d) {
    tri_w(tx, col, ts, ao, hint, a, b, c);
    tri_w(tx, col, ts, ao, hint, a, c, d);
}

// Vertice com normal suave (sombreamento arredondado)
static void emit_sv(int tx, unsigned int col, float ts, const float *p, float nx, float ny, float nz) {
    float l = sqrtf(nx * nx + ny * ny + nz * nz); if (l < 1e-6f) l = 1;
    float lit = sun_light(nx / l, ny / l, nz / l);
    tvx(&S[tx], (p[0] + p[2] * 0.5f) / ts, (p[1] + p[2] * 0.3f) / ts, mulc(col, lit), p[0], p[1], p[2]);
}

static void box_t(int txs, int txt, unsigned int cs, unsigned int ct, float ts, float ao,
                  float x0, float y0, float z0, float x1, float y1, float z1) {
    float h[3] = { (x0 + x1) / 2, (y0 + y1) / 2, (z0 + z1) / 2 };
    float P[8][3];
    for (int i = 0; i < 8; i++) {
        P[i][0] = (i & 1) ? x1 : x0;
        P[i][1] = (i & 2) ? y1 : y0;
        P[i][2] = (i & 4) ? z1 : z0;
    }
    quad_w(txs, cs, ts, ao, h, P[4], P[5], P[7], P[6]);
    quad_w(txs, cs, ts, ao, h, P[0], P[1], P[3], P[2]);
    quad_w(txs, cs, ts, ao, h, P[0], P[2], P[6], P[4]);
    quad_w(txs, cs, ts, ao, h, P[1], P[3], P[7], P[5]);
    quad_w(txt, ct, ts, 0, h, P[2], P[3], P[7], P[6]);
}

static void cone_t(int tx, unsigned int col, float ts, float cx, float y0, float cz,
                   float r, float h, int seg, float rot) {
    for (int k = 0; k < seg; k++) {
        float a0 = rot + k * 6.2832f / seg, a1 = rot + (k + 1) * 6.2832f / seg, am = (a0 + a1) * 0.5f;
        float p0[3] = { cx + cosf(a0) * r, y0, cz + sinf(a0) * r };
        float p1[3] = { cx + cosf(a1) * r, y0, cz + sinf(a1) * r };
        float ap[3] = { cx, y0 + h, cz };
        emit_sv(tx, col, ts, p0, cosf(a0), 0.55f, sinf(a0));
        emit_sv(tx, col, ts, p1, cosf(a1), 0.55f, sinf(a1));
        emit_sv(tx, col, ts, ap, cosf(am) * 0.3f, 1.0f, sinf(am) * 0.3f);
    }
}

static void frustum_t(int tx, unsigned int col, float ts, float cx, float y0, float cz,
                      float r0, float r1, float h, int seg, float rot) {
    for (int k = 0; k < seg; k++) {
        float a0 = rot + k * 6.2832f / seg, a1 = rot + (k + 1) * 6.2832f / seg;
        float b0[3] = { cx + cosf(a0) * r0, y0, cz + sinf(a0) * r0 };
        float b1[3] = { cx + cosf(a1) * r0, y0, cz + sinf(a1) * r0 };
        float t0[3] = { cx + cosf(a0) * r1, y0 + h, cz + sinf(a0) * r1 };
        float t1[3] = { cx + cosf(a1) * r1, y0 + h, cz + sinf(a1) * r1 };
        emit_sv(tx, col, ts, b0, cosf(a0), 0, sinf(a0));
        emit_sv(tx, col, ts, b1, cosf(a1), 0, sinf(a1));
        emit_sv(tx, col, ts, t1, cosf(a1), 0, sinf(a1));
        emit_sv(tx, col, ts, b0, cosf(a0), 0, sinf(a0));
        emit_sv(tx, col, ts, t1, cosf(a1), 0, sinf(a1));
        emit_sv(tx, col, ts, t0, cosf(a0), 0, sinf(a0));
    }
}

// Elipsoide irregular com normais suaves (copas, arbustos, pedras)
static void blob_t(int tx, unsigned int col, float ts, float cx, float cy, float cz,
                   float rx, float ry, float rz, int seg, int rings, int seed, float jit) {
    float P[8 * 12][3], N[8 * 12][3];
    for (int i = 0; i <= rings; i++) {
        float ph = 3.14159f * i / rings;
        for (int k = 0; k < seg; k++) {
            float th = 6.2832f * k / seg;
            float dx = sinf(ph) * cosf(th), dy = cosf(ph), dz = sinf(ph) * sinf(th);
            float d = (i == 0 || i == rings) ? 1.0f + jit * (lat(i, seed, 5) * 2 - 1)
                                             : 1.0f + jit * (lat(i * 7 + k, seed, 3) * 2 - 1);
            int id = i * seg + k;
            P[id][0] = cx + rx * d * dx; P[id][1] = cy + ry * d * dy; P[id][2] = cz + rz * d * dz;
            N[id][0] = dx; N[id][1] = dy + 0.15f; N[id][2] = dz;
        }
    }
    for (int i = 0; i < rings; i++)
        for (int k = 0; k < seg; k++) {
            int k1 = (k + 1) % seg;
            int a = i * seg + k, b = i * seg + k1, c = (i + 1) * seg + k1, d = (i + 1) * seg + k;
            int q[6] = { a, b, c, a, c, d };
            for (int j = 0; j < 6; j++) emit_sv(tx, col, ts, P[q[j]], N[q[j]][0], N[q[j]][1], N[q[j]][2]);
        }
}

// ---------- Terreno ----------
static float terrain_h(float x, float z) {
    float h = ARENA_H;
    float n = -z;
    float wfade = 1.0f - sstep(0, 130, n > 0 ? n : 0);     // as falesias desaparecem para norte
    float s = z - 272.0f;
    if (s > 0) {
        float hs = ARENA_H - ARENA_H * sstep(0, 38, s) - 0.10f * (s > 38 ? s - 38 : 0);
        if (hs < h) h = hs;
    }
    float w = -x;
    if (w > 0) {
        float hw = ARENA_H - wfade * (24.0f * sstep(0, 30, w) + 0.14f * (w > 30 ? w - 30 : 0));
        if (hw < h) h = hw;
    }
    float e = x - 480.0f;
    if (e > 0) {
        float he = ARENA_H - wfade * (24.0f * sstep(0, 30, e) + 0.14f * (e > 30 ? e - 30 : 0));
        if (he < h) h = he;
    }
    float n1 = fbm2(x * 0.0085f + 3.1f, z * 0.0085f - 1.7f, 4, 5);
    float n2 = fbm2(x * 0.045f, z * 0.045f, 3, 9);
    float amp = 0.45f;
    if (n > 0) {
        float hill = sstep(0, 55, n) * (3.0f + 0.12f * n) + sstep(30, 300, n) * (62.0f * n1 + 6.0f);
        h = ARENA_H + hill;
        if (x < 0 || x > 480) {                               // flancos da colina caem para o mar nas laterais
            float dxo = x < 0 ? -x : x - 480.0f;
            float side = wfade * (24.0f * sstep(0, 30, dxo) + 0.14f * (dxo > 30 ? dxo - 30 : 0));
            h -= side;
        }
        amp = 0.45f + 9.0f * sstep(0, 160, n);
    } else if (s > 0 || w > 0 || e > 0) {
        amp = 1.1f;
    }
    h += (n2 - 0.5f) * amp * 2.0f;
    if (h < -40.0f) h = -40.0f;
    return h;
}

// Caminhos de terra (polilinhas)
static const float PATH_PTS[] = {
    240, 372, 238, 320, 246, 262, 240, 166, -1000, -1000,
    246, 262, 330, 248, 420, 224, 470, 200, -1000, -1000,
    240, 104, 244, 56, 262, 0, 300, -60, 340, -120, 380, -190, -1000, -1000
};

static float path_dist(float x, float z) {
    float best = 1e9f;
    int i = 0, nseg = (int)(sizeof(PATH_PTS) / sizeof(PATH_PTS[0])) / 2;
    while (i < nseg - 1) {
        if (PATH_PTS[i * 2] < -900) { i++; continue; }
        if (PATH_PTS[(i + 1) * 2] < -900) { i += 2; continue; }
        float ax = PATH_PTS[i * 2], az = PATH_PTS[i * 2 + 1];
        float bx = PATH_PTS[(i + 1) * 2], bz = PATH_PTS[(i + 1) * 2 + 1];
        float dx = bx - ax, dz = bz - az, l2 = dx * dx + dz * dz;
        float t = l2 > 0 ? ((x - ax) * dx + (z - az) * dz) / l2 : 0;
        t = clampf(t, 0, 1);
        float px = ax + dx * t - x, pz = az + dz * t - z;
        float d = sqrtf(px * px + pz * pz);
        if (d < best) best = d;
        i++;
    }
    return best;
}

static unsigned int terrain_color(float x, float z, float h, float ny, float lit) {
    float n1 = fbm2(x * 0.017f, z * 0.017f, 3, 21);
    float n2 = fbm2(x * 0.07f + 9.0f, z * 0.07f, 3, 25);
    float t = sstep(0.35f, 0.65f, n1);
    float gk = 0.86f + 0.28f * n2;
    float gr = mixf(92, 132, t) * gk, gg = mixf(140, 148, t) * gk, gb = mixf(56, 68, t) * gk;
    float sk = 0.92f + 0.16f * n2;
    float sr = 238 * sk, sg = 216 * sk, sb = 164 * sk;
    float sandf = 1.0f - sstep(2.0f + (n2 - 0.5f) * 2.5f, 4.6f + (n2 - 0.5f) * 2.5f, h);
    float pm = 1.0f - sstep(5.0f, 12.0f, path_dist(x, z));
    float dk = 0.9f + 0.2f * n2;
    float dr = 176 * dk, dg = 142 * dk, db = 98 * dk;
    float rk = 0.70f + 0.50f * n2;
    float rr = 158 * rk, rg = 148 * rk, rb = 132 * rk;
    float rockf = sstep(0.17f, 0.40f, 1.0f - ny);
    float r = mixf(gr, sr, sandf), g = mixf(gg, sg, sandf), b = mixf(gb, sb, sandf);
    float pmm = pm * (1.0f - rockf);
    r = mixf(r, dr, pmm); g = mixf(g, dg, pmm); b = mixf(b, db, pmm);
    r = mixf(r, rr, rockf); g = mixf(g, rg, rockf); b = mixf(b, rb, rockf);
    if (h < 0) {
        float f = sstep(0, 3, -h);
        r = mixf(r, 176, f); g = mixf(g, 168, f); b = mixf(b, 120, f);
    }
    float k = lit * 1.12f;
    return colf(r * k, g * k, b * k);
}

#define GX0  (-320.0f)
#define GZ0  (-352.0f)
#define GC   16.0f
#define GNX  70
#define GNZ  60
static float hg[GNZ + 1][GNX + 1];
static unsigned int cg[GNZ + 1][GNX + 1];
static unsigned int wcg[GNZ + 1][GNX + 1];

static void build_terrain(void) {
    for (int iz = 0; iz <= GNZ; iz++)
        for (int ix = 0; ix <= GNX; ix++)
            hg[iz][ix] = terrain_h(GX0 + ix * GC, GZ0 + iz * GC);

    for (int iz = 0; iz <= GNZ; iz++)
        for (int ix = 0; ix <= GNX; ix++) {
            int xa = ix > 0 ? ix - 1 : ix, xb = ix < GNX ? ix + 1 : ix;
            int za = iz > 0 ? iz - 1 : iz, zb = iz < GNZ ? iz + 1 : iz;
            float dhx = (hg[iz][xb] - hg[iz][xa]) / ((xb - xa) * GC);
            float dhz = (hg[zb][ix] - hg[za][ix]) / ((zb - za) * GC);
            float nx = -dhx, ny = 1.0f, nz = -dhz;
            float l = sqrtf(nx * nx + ny * ny + nz * nz);
            nx /= l; ny /= l; nz /= l;
            float x = GX0 + ix * GC, z = GZ0 + iz * GC, h = hg[iz][ix];
            float lit = sun_light(nx, ny, nz);
            cg[iz][ix] = terrain_color(x, z, h, ny, lit);

            // agua: cor e transparencia pela profundidade
            float d = -h;
            unsigned int wc;
            if (d <= -0.6f) wc = RGBA(255, 255, 255, 0);
            else {
                float dd = d < 0 ? 0 : d;
                float a = sstep(0, 2.5f, d + 0.6f) * 0.22f + sstep(1.0f, 16.0f, dd) * 0.70f;
                float f = sstep(0, 25, dd);
                float wr = mixf(92, 14, f), wg = mixf(206, 66, f), wb = mixf(198, 132, f);
                if (f < 0.4f) { wr = mixf(wr, 70, 0.0f); }
                float foam = (1.0f - sstep(0, 1.6f, d + 0.3f));
                wr = mixf(wr, 245, foam * 0.75f); wg = mixf(wg, 250, foam * 0.75f); wb = mixf(wb, 250, foam * 0.75f);
                if (foam * 0.7f > a) a = foam * 0.7f;
                wc = RGBA((int)clampf(wr, 0, 255), (int)clampf(wg, 0, 255), (int)clampf(wb, 0, 255), (int)(clampf(a, 0, 1) * 255));
            }
            wcg[iz][ix] = wc;
        }

    TSink *t = &S[TX_DETAIL], *w = &S[TX_WATER];
    for (int iz = 0; iz < GNZ; iz++)
        for (int ix = 0; ix < GNX; ix++) {
            float h00 = hg[iz][ix], h10 = hg[iz][ix + 1], h11 = hg[iz + 1][ix + 1], h01 = hg[iz + 1][ix];
            float x0 = GX0 + ix * GC, z0 = GZ0 + iz * GC, x1 = x0 + GC, z1 = z0 + GC;
            float hmax = fmaxf(fmaxf(h00, h10), fmaxf(h11, h01));
            float hmin = fminf(fminf(h00, h10), fminf(h11, h01));
            if (hmax > -28.0f) {
                float p[4][3] = { { x0, h00, z0 }, { x1, h10, z0 }, { x1, h11, z1 }, { x0, h01, z1 } };
                unsigned int c[4] = { cg[iz][ix], cg[iz][ix + 1], cg[iz + 1][ix + 1], cg[iz + 1][ix] };
                int q[6];
                if ((ix + iz) & 1) { q[0] = 0; q[1] = 1; q[2] = 2; q[3] = 0; q[4] = 2; q[5] = 3; }
                else               { q[0] = 0; q[1] = 1; q[2] = 3; q[3] = 1; q[4] = 2; q[5] = 3; }
                for (int j = 0; j < 6; j++)
                    tvx(t, p[q[j]][0] / 48.0f, p[q[j]][2] / 48.0f, c[q[j]], p[q[j]][0], p[q[j]][1], p[q[j]][2]);
            }
            if (hmin < 1.4f) {
                float p[4][3] = { { x0, 0, z0 }, { x1, 0, z0 }, { x1, 0, z1 }, { x0, 0, z1 } };
                unsigned int c[4] = { wcg[iz][ix], wcg[iz][ix + 1], wcg[iz + 1][ix + 1], wcg[iz + 1][ix] };
                int q[6] = { 0, 1, 2, 0, 2, 3 };
                for (int j = 0; j < 6; j++)
                    tvx(w, p[q[j]][0] / 44.0f, p[q[j]][2] / 44.0f, c[q[j]], p[q[j]][0], p[q[j]][1], p[q[j]][2]);
            }
        }
}

// ---------- Objetos do cenario ----------
static float occ[96][3];
static int nocc = 0;
static void add_occ(float x, float z, float r) { if (nocc < 96) { occ[nocc][0] = x; occ[nocc][1] = z; occ[nocc][2] = r; nocc++; } }
static int occupied(float x, float z, float r) {
    for (int i = 0; i < nocc; i++) {
        float dx = x - occ[i][0], dz = z - occ[i][1], rr = r + occ[i][2];
        if (dx * dx + dz * dz < rr * rr) return 1;
    }
    return 0;
}

static int ok_spot(float x, float z, float minh) {
    float h = terrain_h(x, z);
    if (h < minh) return 0;
    float hx = terrain_h(x + 6, z) - terrain_h(x - 6, z);
    float hz = terrain_h(x, z + 6) - terrain_h(x, z - 6);
    if (fabsf(hx) > 7.0f || fabsf(hz) > 7.0f) return 0;
    if (x > -8 && x < 488 && z > -8 && z < 280) return 0;
    if (path_dist(x, z) < 12.0f) return 0;
    return 1;
}

static void pine(float x, float z, float h, int seed) {
    float y0 = terrain_h(x, z) - 1.0f;
    float tint = 0.82f + 0.36f * lat(seed, 1, 3);
    float sc = h / 50.0f;
    frustum_t(TX_BARK, colf(120 * tint, 92 * tint, 66 * tint), 9, x, y0, z, 2.2f * sc, 1.2f * sc, h * 0.40f, 7, seed * 0.7f);
    for (int i = 0; i < 4; i++) {
        float r = h * 0.30f * (1.0f - 0.20f * i) + 1.0f;
        float by = y0 + h * (0.14f + 0.19f * i), th = h * (0.38f - 0.03f * i);
        float kk = tint * (0.92f + 0.14f * i / 3.0f);
        cone_t(TX_LEAF, colf(34 * kk * 1.35f, 86 * kk * 1.35f, 44 * kk * 1.35f), 15, x, by, z, r, th, 8, seed * 0.37f + i * 0.4f);
    }
    add_occ(x, z, h * 0.16f);
}

static void oak(float x, float z, float h, int seed) {
    float y0 = terrain_h(x, z) - 1.0f;
    float tint = 0.80f + 0.40f * lat(seed, 2, 3);
    float sc = h / 40.0f;
    frustum_t(TX_BARK, colf(128 * tint, 98 * tint, 70 * tint), 9, x, y0, z, 2.6f * sc, 1.5f * sc, h * 0.48f, 7, seed * 0.5f);
    unsigned int g = colf(70 * tint * 1.35f, 118 * tint * 1.35f, 44 * tint * 1.35f);
    blob_t(TX_LEAF, g, 16, x, y0 + h * 0.66f, z, h * 0.40f, h * 0.30f, h * 0.40f, 9, 5, seed, 0.16f);
    blob_t(TX_LEAF, mulc(g, 1.10f), 16, x + h * 0.14f, y0 + h * 0.78f, z - h * 0.10f, h * 0.26f, h * 0.22f, h * 0.26f, 8, 4, seed + 7, 0.18f);
    add_occ(x, z, h * 0.22f);
}

static void boulder(float x, float z, float sz, int seed) {
    float y0 = terrain_h(x, z);
    float k = 0.75f + 0.5f * lat(seed, 9, 1);
    blob_t(TX_ROCK, colf(168 * k, 158 * k, 142 * k), 18, x, y0 + sz * 0.25f, z, sz, sz * 0.62f, sz * 0.85f, 7, 4, seed, 0.30f);
}

static void palm(float x, float z, float h, float lean, float yaw, int seed) {
    float y0 = terrain_h(x, z) - 0.5f;
    float px = x, pz = z, py = y0;
    float seg = h / 5.0f;
    float lx = cosf(yaw) * lean, lz = sinf(yaw) * lean;
    for (int i = 0; i < 5; i++) {
        float r0 = 2.0f - i * 0.22f, r1 = 2.0f - (i + 1) * 0.22f;
        frustum_t(TX_BARK, colf(168, 140, 104), 8, px, py, pz, r0, r1, seg, 6, 0.3f);
        py += seg; px += lx; pz += lz;
    }
    for (int k = 0; k < 8; k++) {
        float a = yaw + k * 0.7854f + lat(seed, k, 2) * 0.3f;
        float len = 20.0f + 6.0f * lat(k, seed, 4);
        float dx = cosf(a), dz = sinf(a), nx = -dz, nz = dx;
        float prev[2][3];
        for (int s = 0; s <= 4; s++) {
            float t = s / 4.0f;
            float w = 3.4f * (1.0f - 0.78f * t);
            float cx = px + dx * len * t, cz = pz + dz * len * t;
            float cy = py + 7.0f * sinf(t * 2.2f) - 9.0f * t * t;
            float cur[2][3] = { { cx + nx * w, cy, cz + nz * w }, { cx - nx * w, cy, cz - nz * w } };
            if (s > 0) {
                unsigned int c = colf((52 + 40 * t) * 1.35f, (118 + 30 * t) * 1.35f, (46 + 12 * t) * 1.35f);
                emit_sv(TX_LEAF, c, 12, prev[0], 0, 1, 0.2f); emit_sv(TX_LEAF, c, 12, prev[1], 0, 1, 0.2f); emit_sv(TX_LEAF, c, 12, cur[1], 0, 1, 0.2f);
                emit_sv(TX_LEAF, c, 12, prev[0], 0, 1, 0.2f); emit_sv(TX_LEAF, c, 12, cur[1], 0, 1, 0.2f); emit_sv(TX_LEAF, c, 12, cur[0], 0, 1, 0.2f);
            }
            for (int j = 0; j < 2; j++) for (int q = 0; q < 3; q++) prev[j][q] = cur[j][q];
        }
    }
    blob_t(TX_BARK, colf(140, 100, 70), 8, px + 1.5f, py - 2.5f, pz, 1.6f, 1.6f, 1.6f, 6, 3, seed, 0.1f);
    add_occ(x, z, 6);
}

// Telhado de quatro aguas
static void hip_roof(int tx, unsigned int col, float ts, float cx, float y0, float cz,
                     float hw, float hd, float h, float rl) {
    float hint[3] = { cx, y0 + h * 0.3f, cz };
    float c00[3] = { cx - hw, y0, cz - hd }, c10[3] = { cx + hw, y0, cz - hd };
    float c11[3] = { cx + hw, y0, cz + hd }, c01[3] = { cx - hw, y0, cz + hd };
    float r0[3] = { cx - rl, y0 + h, cz }, r1[3] = { cx + rl, y0 + h, cz };
    quad_w(tx, col, ts, 0, hint, c01, c11, r1, r0);
    quad_w(tx, col, ts, 0, hint, c10, c00, r0, r1);
    tri_w(tx, col, ts, 0, hint, c00, c01, r0);
    tri_w(tx, col, ts, 0, hint, c11, c10, r1);
    // beiral (faixa fina por baixo)
    box_t(TX_PLASTER, TX_PLASTER, colf(210, 200, 182), colf(210, 200, 182), 20, 0, cx - hw, y0 - 1.2f, cz - hd, cx + hw, y0 + 0.2f, cz + hd);
}

static void window_s(float x, float y, float z, int face, unsigned int glass, unsigned int frame) {
    // face: 0 = +z, 1 = -z, 2 = -x, 3 = +x
    float w = 3.2f, hh = 4.6f, t = 0.7f;
    if (face == 0) {
        box_t(TX_PLASTER, TX_PLASTER, frame, frame, 12, 0, x - w - 0.8f, y - hh - 0.8f, z, x + w + 0.8f, y + hh + 0.8f, z + t);
        box_t(TX_PLASTER, TX_PLASTER, glass, glass, 12, 0, x - w, y - hh, z + t, x + w, y + hh, z + t + 0.4f);
    } else if (face == 1) {
        box_t(TX_PLASTER, TX_PLASTER, frame, frame, 12, 0, x - w - 0.8f, y - hh - 0.8f, z - t, x + w + 0.8f, y + hh + 0.8f, z);
        box_t(TX_PLASTER, TX_PLASTER, glass, glass, 12, 0, x - w, y - hh, z - t - 0.4f, x + w, y + hh, z - t);
    } else if (face == 2) {
        box_t(TX_PLASTER, TX_PLASTER, frame, frame, 12, 0, x - t, y - hh - 0.8f, z - w - 0.8f, x, y + hh + 0.8f, z + w + 0.8f);
        box_t(TX_PLASTER, TX_PLASTER, glass, glass, 12, 0, x - t - 0.4f, y - hh, z - w, x - t, y + hh, z + w);
    } else {
        box_t(TX_PLASTER, TX_PLASTER, frame, frame, 12, 0, x, y - hh - 0.8f, z - w - 0.8f, x + t, y + hh + 0.8f, z + w + 0.8f);
        box_t(TX_PLASTER, TX_PLASTER, glass, glass, 12, 0, x + t, y - hh, z - w, x + t + 0.4f, y + hh, z + w);
    }
}

// Casa branca mediterranica (usada na colina)
static void house(float cx, float cz, float w, float d, float wh, unsigned int wall, unsigned int roof) {
    float hw = w / 2, hd = d / 2;
    float g0 = terrain_h(cx - hw, cz - hd), g1 = terrain_h(cx + hw, cz - hd);
    float g2 = terrain_h(cx + hw, cz + hd), g3 = terrain_h(cx - hw, cz + hd);
    float gmax = fmaxf(fmaxf(g0, g1), fmaxf(g2, g3)), gmin = fminf(fminf(g0, g1), fminf(g2, g3));
    if (gmax < 3.0f) return;
    float y0 = gmax + 0.3f;
    unsigned int stone = colf(166, 158, 144), glass = colf(46, 76, 112), frame = colf(246, 244, 238);
    box_t(TX_STONE, TX_STONE, stone, stone, 14, 0.2f, cx - hw - 1, gmin - 3, cz - hd - 1, cx + hw + 1, y0, cz + hd + 1);
    box_t(TX_PLASTER, TX_PLASTER, wall, wall, 22, 0.35f, cx - hw, y0, cz - hd, cx + hw, y0 + wh, cz + hd);
    int nw = (int)(w / 13.0f); if (nw < 1) nw = 1;
    for (int i = 0; i < nw; i++) {
        float wx = cx - hw + (i + 0.5f) * (w / nw);
        if (i == nw / 2 && nw > 1) {
            box_t(TX_WOOD, TX_WOOD, colf(110, 76, 48), colf(110, 76, 48), 8, 0, wx - 3, y0, cz + hd, wx + 3, y0 + 10, cz + hd + 0.7f);
        } else {
            window_s(wx, y0 + wh * 0.55f, cz + hd, 0, glass, frame);
        }
    }
    window_s(cx - hw, y0 + wh * 0.55f, cz, 2, glass, frame);
    window_s(cx + hw, y0 + wh * 0.55f, cz, 3, glass, frame);
    float ohw = hw + 2.5f, ohd = hd + 2.5f;
    float rl = ohw - ohd; if (rl < 0) rl = 0;
    hip_roof(TX_ROOF, roof, 12, cx, y0 + wh, cz, ohw, ohd, ohd * 0.62f, rl);
    add_occ(cx, cz, w * 0.7f + 6);
}

// Casa principal da arena (colisao = walls[4])
static void villa(const Rect *r) {
    float x0 = r->x, z0 = r->y, x1 = r->x + r->w, z1 = r->y + r->h;
    float y0 = ARENA_H + 0.3f, cx = (x0 + x1) / 2;
    unsigned int plas = colf(240, 226, 198), plas2 = colf(228, 214, 188);
    unsigned int stone = colf(178, 170, 156), roofc = colf(236, 114, 70);
    unsigned int glass = colf(44, 74, 112), frame = colf(248, 246, 240), wood = colf(116, 76, 46);
    float wh = 26.0f;
    box_t(TX_STONE, TX_STONE, stone, stone, 14, 0.2f, x0 - 3, y0 - 3, z0 - 3, x1 + 3, y0 + 2.0f, z1 + 3);
    float by = y0 + 2.0f;
    float zb = z1 - 12.0f;                                   // fachada do corpo principal
    box_t(TX_PLASTER, TX_PLASTER, plas, plas2, 22, 0.35f, x0, by, z0, x1, by + wh, zb);
    // varanda: laje e colunas
    box_t(TX_PLASTER, TX_STONE, plas2, stone, 22, 0, x0, by + wh - 8.0f, zb, x1, by + wh - 5.0f, z1);
    for (int i = 0; i < 6; i++) {
        float xx = x0 + 3.0f + i * ((x1 - x0 - 6.0f) / 5.0f);
        box_t(TX_STONE, TX_STONE, colf(214, 206, 190), colf(214, 206, 190), 10, 0.2f, xx - 1.8f, by, z1 - 5.0f, xx + 1.8f, by + wh - 8.0f, z1 - 1.4f);
    }
    // degraus
    box_t(TX_STONE, TX_STONE, stone, stone, 14, 0, cx - 10, y0 - 1, z1, cx + 10, y0 + 1.4f, z1 + 4);
    // porta e janelas da fachada
    box_t(TX_WOOD, TX_WOOD, wood, wood, 8, 0, cx - 5, by, zb, cx + 5, by + 14, zb + 0.8f);
    float wxs[4] = { x0 + 11, x0 + 28, x1 - 28, x1 - 11 };
    for (int i = 0; i < 4; i++) window_s(wxs[i], by + 12.0f, zb, 0, glass, frame);
    window_s(x0, by + 12.0f, z0 + 16, 2, glass, frame); window_s(x0, by + 12.0f, z0 + 30, 2, glass, frame);
    window_s(x1, by + 12.0f, z0 + 16, 3, glass, frame); window_s(x1, by + 12.0f, z0 + 30, 3, glass, frame);
    window_s(cx - 14, by + 12.0f, z0, 1, glass, frame); window_s(cx + 14, by + 12.0f, z0, 1, glass, frame);
    // telhado
    float rcz = (z0 + zb) / 2;
    float hw = (x1 - x0) / 2 + 4.0f, hd = (zb - z0) / 2 + 4.0f;
    float rh = 17.0f, rl = hw - hd; if (rl < 0) rl = 0;
    hip_roof(TX_ROOF, roofc, 12, cx, by + wh, rcz, hw, hd, rh, rl);
    // trapeiras
    float dz = rcz + hd * 0.55f, dy = by + wh + rh * 0.45f;
    for (int i = -1; i <= 1; i++) {
        float dx = cx + i * 20.0f;
        box_t(TX_PLASTER, TX_PLASTER, plas, plas2, 20, 0.2f, dx - 4.2f, dy - 1.5f, dz - 3.0f, dx + 4.2f, dy + 7.0f, dz + 3.0f);
        window_s(dx, dy + 3.0f, dz + 3.0f, 0, glass, frame);
        hip_roof(TX_ROOF, roofc, 12, dx, dy + 7.0f, dz, 5.6f, 4.4f, 3.6f, 0.0f);
    }
    // chamine
    box_t(TX_STONE, TX_STONE, colf(176, 120, 96), colf(176, 120, 96), 10, 0, x0 + 12, by + wh + 8, z0 + 8, x0 + 18, by + wh + 22, z0 + 14);
    add_occ(cx, (z0 + z1) / 2, 60);
}

static void hedge(const Rect *r) {
    float x0 = r->x, z0 = r->y, x1 = r->x + r->w, z1 = r->y + r->h;
    float y = ARENA_H;
    unsigned int g = colf(58 * 1.5f, 112 * 1.5f, 42 * 1.5f), g2 = colf(74 * 1.5f, 130 * 1.5f, 50 * 1.5f);
    box_t(TX_LEAF, TX_LEAF, g, g2, 10, 0.35f, x0, y - 1.5f, z0, x1, y + 11.0f, z1);
    box_t(TX_LEAF, TX_LEAF, g2, g2, 10, 0, x0 + 1.2f, y + 11.0f, z0 + 1.2f, x1 - 1.2f, y + 14.0f, z1 - 1.2f);
}

static void ruin_wall(const Rect *r) {
    float x0 = r->x, z0 = r->y, x1 = r->x + r->w, z1 = r->y + r->h;
    float y = ARENA_H;
    unsigned int s1 = colf(184, 176, 160), s2 = colf(206, 198, 182);
    box_t(TX_STONE, TX_STONE, s1, s2, 12, 0.3f, x0, y - 1, z0, x1, y + 13, z1);
    box_t(TX_STONE, TX_STONE, s1, s2, 12, 0.2f, x0 + 2, y + 13, z0 + 1, x0 + (x1 - x0) * 0.55f, y + 17, z1 - 1);
    box_t(TX_STONE, TX_STONE, s1, s2, 12, 0.2f, x1 - 7, y - 1, z1, x1 - 1, y + 4, z1 + 5);
    box_t(TX_STONE, TX_STONE, s1, s2, 12, 0.2f, x0 + 4, y - 1, z0 - 4, x0 + 9, y + 3, z0);
}

static void crates(const Rect *r) {
    float x0 = r->x, z0 = r->y, x1 = r->x + r->w, z1 = r->y + r->h;
    float y = ARENA_H;
    unsigned int w1 = colf(190, 140, 88), w2 = colf(210, 160, 104);
    box_t(TX_WOOD, TX_WOOD, w1, w2, 12, 0.3f, x0, y - 1, z0, x1, y + 16, z1);
    box_t(TX_WOOD, TX_WOOD, w1, w2, 12, 0.2f, x0 + 3, y + 16, z0 + 3, x1 - 5, y + 25, z1 - 5);
    box_t(TX_WOOD, TX_WOOD, mulc(w1, 0.7f), mulc(w1, 0.7f), 12, 0, x0 - 0.5f, y + 6.5f, z0 - 0.5f, x1 + 0.5f, y + 8.5f, z1 + 0.5f);
}

static void border_walls(void) {
    unsigned int c1 = colf(190, 182, 166), c2 = colf(214, 206, 190);
    for (int i = 0; i < 4; i++) {
        Rect *r = &walls[i];
        box_t(TX_STONE, TX_STONE, c1, c2, 16, 0.3f, r->x, ARENA_H - 3, r->y, r->x + r->w, ARENA_H + 6, r->y + r->h);
        float e = 1.0f;
        box_t(TX_STONE, TX_STONE, c2, c2, 16, 0, r->x - e, ARENA_H + 6, r->y - e, r->x + r->w + e, ARENA_H + 7.4f, r->y + r->h + e);
    }
}

static void pier(float x, float z0, float z1) {
    unsigned int wd = colf(190, 148, 100), dk = colf(120, 90, 60);
    for (float z = z0; z < z1; z += 6.0f) {
        box_t(TX_WOOD, TX_WOOD, wd, mulc(wd, 1.05f), 8, 0.2f, x - 6, 1.6f, z, x + 6, 2.8f, z + 5.4f);
    }
    for (float z = z0 + 2.0f; z < z1; z += 16.0f) {
        box_t(TX_BARK, TX_BARK, dk, dk, 8, 0.1f, x - 7.2f, -8, z, x - 5.6f, 6.5f, z + 1.6f);
        box_t(TX_BARK, TX_BARK, dk, dk, 8, 0.1f, x + 5.6f, -8, z, x + 7.2f, 6.5f, z + 1.6f);
    }
}

static void lighthouse(float x, float z) {
    float g = terrain_h(x, z);
    box_t(TX_STONE, TX_STONE, colf(170, 160, 146), colf(170, 160, 146), 14, 0.2f, x - 15, g - 6, z - 15, x + 15, g + 6, z + 15);
    for (int i = 0; i < 4; i++) {
        float y0 = g + 6 + i * 20, rr = 9.0f - i * 1.1f;
        unsigned int c = (i % 2 == 0) ? colf(240, 238, 232) : colf(210, 60, 54);
        frustum_t(TX_PLASTER, c, 18, x, y0, z, rr, rr - 1.1f, 20, 10, 0.2f);
    }
    float gt = g + 6 + 80;
    box_t(TX_STONE, TX_STONE, colf(70, 70, 76), colf(70, 70, 76), 10, 0, x - 11, gt, z - 11, x + 11, gt + 2, z + 11);
    g_emit = 1;
    box_t(TX_PLASTER, TX_PLASTER, colf(255, 236, 150), colf(255, 236, 150), 10, 0, x - 5, gt + 2, z - 5, x + 5, gt + 12, z + 5);
    g_emit = 0;
    cone_t(TX_ROOF, colf(190, 50, 46), 12, x, gt + 12, z, 9, 10, 10, 0.3f);
    add_occ(x, z, 22);
}

static void build_props(void) {
    int i;
    border_walls();
    villa(&walls[4]);
    for (i = 5; i <= 8; i++) hedge(&walls[i]);
    ruin_wall(&walls[9]); ruin_wall(&walls[10]);
    crates(&walls[11]); crates(&walls[12]);

    // casas na colina (norte)
    house(60, -78, 34, 26, 20, colf(244, 240, 230), colf(64, 112, 196));
    house(150, -118, 30, 24, 18, colf(246, 242, 232), colf(64, 112, 196));
    house(360, -96, 38, 28, 20, colf(242, 236, 224), colf(224, 106, 66));
    house(440, -150, 30, 24, 18, colf(246, 242, 232), colf(64, 112, 196));
    house(560, -110, 34, 26, 19, colf(240, 232, 216), colf(220, 104, 64));
    house(-60, -190, 30, 24, 18, colf(244, 240, 230), colf(64, 112, 196));
    lighthouse(660, -150);
    pier(300, 286.0f, 352.0f);

    // pinheiros e carvalhos nas colinas
    int placed = 0, tries = 0;
    while (placed < 85 && tries < 1800) {
        tries++;
        float x = -300 + rnd() * 1060, z = -340 + rnd() * 330;
        if (!ok_spot(x, z, 9.0f) || occupied(x, z, 9)) continue;
        pine(x, z, 46 + rnd() * 26, placed + 3);
        placed++;
    }
    placed = 0; tries = 0;
    while (placed < 26 && tries < 1500) {
        tries++;
        float x = -240 + rnd() * 900, z = -300 + rnd() * 290;
        if (!ok_spot(x, z, 8.5f) || occupied(x, z, 14)) continue;
        oak(x, z, 34 + rnd() * 12, placed + 40);
        placed++;
    }
    // palmeiras na praia sul
    placed = 0; tries = 0;
    while (placed < 4 && tries < 800) {
        tries++;
        float x = (rnd() < 0.5f) ? -20 + rnd() * 50 : 450 + rnd() * 60, z = 286 + rnd() * 40;
        float h = terrain_h(x, z);
        if (h < 1.2f || h > 4.8f || occupied(x, z, 10) || path_dist(x, z) < 14) continue;
        palm(x, z, 30 + rnd() * 6, 1.2f, rnd() * 6.28f, placed + 70);
        placed++;
    }
    // pedras junto as falesias e na praia
    placed = 0; tries = 0;
    while (placed < 26 && tries < 1500) {
        tries++;
        float x = -90 + rnd() * 660, z = -40 + rnd() * 400;
        if (x > -4 && x < 484 && z > -4 && z < 276) continue;
        float h = terrain_h(x, z);
        if (h < -1.0f || h > 14.0f) continue;
        boulder(x, z, 5.0f + rnd() * 8.0f, placed + 5);
        placed++;
    }
}

// ---------- Construir o mundo (uma unica vez) ----------
static void build_world(void) {
    if (world_ready) return;
    S[TX_DETAIL]  = (TSink){ buf_dt, 0, (int)(sizeof(buf_dt) / sizeof(TV)) };
    S[TX_ROCK]    = (TSink){ buf_rk, 0, (int)(sizeof(buf_rk) / sizeof(TV)) };
    S[TX_WOOD]    = (TSink){ buf_wd, 0, (int)(sizeof(buf_wd) / sizeof(TV)) };
    S[TX_ROOF]    = (TSink){ buf_rf, 0, (int)(sizeof(buf_rf) / sizeof(TV)) };
    S[TX_PLASTER] = (TSink){ buf_pl, 0, (int)(sizeof(buf_pl) / sizeof(TV)) };
    S[TX_LEAF]    = (TSink){ buf_lf, 0, (int)(sizeof(buf_lf) / sizeof(TV)) };
    S[TX_BARK]    = (TSink){ buf_bk, 0, (int)(sizeof(buf_bk) / sizeof(TV)) };
    S[TX_STONE]   = (TSink){ buf_st, 0, (int)(sizeof(buf_st) / sizeof(TV)) };
    S[TX_WATER]   = (TSink){ buf_wt, 0, (int)(sizeof(buf_wt) / sizeof(TV)) };
    rs = 20240611u;
    gen_textures();
    build_terrain();
    build_props();
    for (int t = 0; t < TX_COUNT; t++) S[t].n -= S[t].n % 3;
    sceKernelDcacheWritebackAll();
    world_ready = 1;
}

// ---------- Elementos dinamicos (provisorios): sombras, personagens, tiros ----------
static void put_v(Sink *s, unsigned int c, const float *p) {
    if (s->n >= s->cap) return;
    V3 *o = &s->v[s->n++];
    o->color = c; o->x = p[0]; o->y = p[1]; o->z = p[2];
}
static void put_tri(Sink *s, unsigned int c, const float *a, const float *b, const float *d) {
    if (s->n + 3 > s->cap) return;
    put_v(s, c, a); put_v(s, c, b); put_v(s, c, d);
}
static void put_quad(Sink *s, unsigned int c, const float *a, const float *b, const float *d, const float *e) {
    put_tri(s, c, a, b, d);
    put_tri(s, c, a, d, e);
}

// Caixa orientada: origem (ox,oy,oz); frente d=(dx,dz); lado n=(-dz,dx).
static void box_o(Sink *s, float ox, float oy, float oz, float dx, float dz,
                  float f0, float f1, float u0, float u1, float s0, float s1, unsigned int col) {
    float nx = -dz, nz = dx;
    float P[8][3];
    for (int i = 0; i < 8; i++) {
        float f  = (i & 1) ? f1 : f0;
        float u  = (i & 2) ? u1 : u0;
        float sd = (i & 4) ? s1 : s0;
        P[i][0] = ox + dx * f + nx * sd;
        P[i][1] = oy + u;
        P[i][2] = oz + dz * f + nz * sd;
    }
    put_quad(s, mulc(col, face_light(dx, 0, dz)),    P[1], P[3], P[7], P[5]);
    put_quad(s, mulc(col, face_light(-dx, 0, -dz)),  P[0], P[4], P[6], P[2]);
    put_quad(s, mulc(col, face_light(nx, 0, nz)),    P[4], P[5], P[7], P[6]);
    put_quad(s, mulc(col, face_light(-nx, 0, -nz)),  P[0], P[2], P[3], P[1]);
    put_quad(s, mulc(col, face_light(0, 1, 0)),      P[2], P[6], P[7], P[3]);
}

static void shadow(Sink *s, const Fighter *f) {
    float cx = f->x + SIZE / 2 + 1.5f, cz = f->y + SIZE / 2 + 2.0f;
    float gy = terrain_h(cx, cz) + 0.9f;
    unsigned int c = RGBA(0, 0, 0, 95);
    for (int i = 0; i < 8; i++) {
        float a0 = i * 0.7854f, a1 = (i + 1) * 0.7854f;
        float p0[3] = { cx, gy, cz };
        float p1[3] = { cx + cosf(a0) * 9.5f, gy, cz + sinf(a0) * 8.0f };
        float p2[3] = { cx + cosf(a1) * 9.5f, gy, cz + sinf(a1) * 8.0f };
        put_tri(s, c, p0, p1, p2);
    }
}

// Personagem 3D simples (sera redesenhado na fase dos personagens)
static void char3d(Sink *s, const Fighter *f, int si) {
    const Skin *k = &skins[si % NUM_SKINS];
    float ox = f->x + SIZE / 2, oz = f->y + SIZE / 2;
    float dx = f->dirx, dz = f->diry;
    float l = sqrtf(dx * dx + dz * dz);
    if (l < 0.01f) { dx = 1; dz = 0; } else { dx /= l; dz /= l; }

    float st = sinf(f->anim) * 3.0f;
    float oy = terrain_h(ox, oz) + fabsf(sinf(f->anim)) * 0.9f;
    unsigned int shirt  = f->flash > 0 ? RGB(255, 255, 255) : k->shirt;
    unsigned int sleeve = f->flash > 0 ? RGB(255, 210, 210) : k->sleeve;
    unsigned int boots  = mulc(k->pants, 0.55f);
    unsigned int dark   = RGB(30, 30, 40);

    box_o(s, ox, oy, oz, dx, dz, -2.5f + st, 2.5f + st, 2.5f, 9, -5.0f, -1.5f, k->pants);
    box_o(s, ox, oy, oz, dx, dz, -2.5f + st, 3.0f + st, 0, 2.5f, -5.2f, -1.3f, boots);
    box_o(s, ox, oy, oz, dx, dz, -2.5f - st, 2.5f - st, 2.5f, 9, 1.5f, 5.0f, k->pants);
    box_o(s, ox, oy, oz, dx, dz, -2.5f - st, 3.0f - st, 0, 2.5f, 1.3f, 5.2f, boots);
    box_o(s, ox, oy, oz, dx, dz, -7.5f, -3.5f, 10, 19, -4.5f, 4.5f, k->accent);
    box_o(s, ox, oy, oz, dx, dz, -3.5f, 3.5f, 9, 19.5f, -6, 6, shirt);
    box_o(s, ox, oy, oz, dx, dz, 0, 9, 12.5f, 16.5f, 4.5f, 7.5f, sleeve);
    box_o(s, ox, oy, oz, dx, dz, 0, 9, 12.5f, 16.5f, -7.5f, -4.5f, sleeve);
    box_o(s, ox, oy, oz, dx, dz, 8, 11, 12.7f, 15.7f, 2.5f, 6.0f, k->skin);
    box_o(s, ox, oy, oz, dx, dz, 8, 11, 12.7f, 15.7f, -6.0f, -2.5f, k->skin);
    box_o(s, ox, oy, oz, dx, dz, 3, 17, 12.5f, 15.5f, -1.5f, 1.5f, RGB(55, 55, 62));
    box_o(s, ox, oy, oz, dx, dz, -4, 4, 19.5f, 27.5f, -4, 4, k->skin);
    box_o(s, ox, oy, oz, dx, dz, -4.5f, 0.5f, 24, 28.5f, -4.5f, 4.5f, k->hair);
    box_o(s, ox, oy, oz, dx, dz, -4.3f, 4.3f, 22, 23.4f, -4.3f, 4.3f, k->accent);
    box_o(s, ox, oy, oz, dx, dz, 4, 4.5f, 23.8f, 25.6f, -2.8f, -1.2f, dark);
    box_o(s, ox, oy, oz, dx, dz, 4, 4.5f, 23.8f, 25.6f, 1.2f, 2.8f, dark);
}

// ---------- Ceu ----------
static void draw_sky(float hy, int frame) {
    Vertex *v = (Vertex *)sceGuGetMemory(4 * sizeof(Vertex));
    if (hy > 272) hy = 272;
    if (hy > 1) {
        unsigned int top = RGBA(52, 112, 204, 255), hor = RGBA(HAZE_R, HAZE_G, HAZE_B, 255);
        v[0].color = top; v[0].x = 0;   v[0].y = 0;  v[0].z = 0;
        v[1].color = top; v[1].x = 480; v[1].y = 0;  v[1].z = 0;
        v[2].color = hor; v[2].x = 0;   v[2].y = (short)hy; v[2].z = 0;
        v[3].color = hor; v[3].x = 480; v[3].y = (short)hy; v[3].z = 0;
        sceGuDrawArray(GU_TRIANGLE_STRIP, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, 4, 0, v);

        // nuvens suaves (leques com transparencia nas bordas)
        sceGuEnable(GU_BLEND);
        sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0);
        for (int k = 0; k < 6; k++) {
            float cx = fmodf(k * 113.0f + frame * 0.12f, 620.0f) - 70.0f;
            float cy = hy * (0.25f + 0.13f * (k % 4));
            float rx = 46.0f + 10.0f * (k % 3), ry = 11.0f + 3.0f * (k % 2);
            Vertex *f = (Vertex *)sceGuGetMemory(14 * sizeof(Vertex));
            f[0].color = RGBA(255, 255, 255, 170); f[0].x = (short)cx; f[0].y = (short)cy; f[0].z = 0;
            for (int j = 0; j < 13; j++) {
                float a = j * 6.2832f / 12.0f;
                f[j + 1].color = RGBA(255, 255, 255, 0);
                f[j + 1].x = (short)(cx + cosf(a) * rx); f[j + 1].y = (short)(cy + sinf(a) * ry); f[j + 1].z = 0;
            }
            sceGuDrawArray(GU_TRIANGLE_FAN, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, 14, 0, f);
        }
        sceGuDisable(GU_BLEND);
    }
}

static void draw_sink(int t) {
    TSink *s = &S[t];
    int n = s->n - (s->n % 3);
    if (n < 3) return;
    bind_tex(t);
    sceGumDrawArray(GU_TRIANGLES, TV_TYPE, n, 0, s->v);
}

// backdrop: 0 = jogo, 1 = fundo cinematografico (menu / procura)
static void render_scene(int frame, int backdrop) {
    ScePspFVector3 eye, ctr, up = { 0.0f, 1.0f, 0.0f };
    float shx = 0, shy = 0;

    if (backdrop) {
        float a = frame * 0.0035f + 0.6f;
        eye.x = 240 + cosf(a) * 640.0f;
        eye.y = 330.0f + 30.0f * sinf(frame * 0.01f);
        eye.z = 136 + sinf(a) * 640.0f;
        ctr.x = 240; ctr.y = 20.0f; ctr.z = 136;
    } else {
        // Camera cinematografica: comeca baixa e junto ao jogador, e sobe ate a vista de jogo
        float k = (state == ST_COUNTDOWN) ? timer / 120.0f : 0.0f;
        k = clampf(k, 0.0f, 1.0f);
        float ease = k * k;
        float follow = 0.25f + 0.60f * ease;
        float tx = 240 + (me.x + SIZE / 2 - 240) * follow;
        float tz = 136 + (me.y + SIZE / 2 - 136) * follow;
        float td = 360 - 140 * ease;
        float tp = 56 - 38 * ease;
        cam_x += (tx - cam_x) * 0.10f;
        cam_z += (tz - cam_z) * 0.10f;
        cam_d += (td - cam_d) * 0.10f;
        cam_p += (tp - cam_p) * 0.10f;
        float pr = cam_p * 0.0174533f;
        if (me.flash > 0) {
            shx = ((rand() % 100) - 50) / 25.0f;
            shy = ((rand() % 100) - 50) / 25.0f;
        }
        eye.x = cam_x + sinf(frame * 0.012f) * 8.0f + shx;
        eye.y = ARENA_H + cam_d * sinf(pr) + sinf(frame * 0.017f) * 2.0f + shy;
        eye.z = cam_z + cam_d * cosf(pr);
        ctr.x = cam_x; ctr.y = ARENA_H; ctr.z = cam_z;
    }

    // linha do horizonte no ecra (para o ceu)
    float hdx = eye.x - ctr.x, hdz = eye.z - ctr.z;
    float pitch = atan2f(eye.y - ctr.y, sqrtf(hdx * hdx + hdz * hdz));
    float hy = 136.0f - (tanf(pitch) / 0.4142f) * 136.0f;

    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    sceGuDisable(GU_TEXTURE_2D);
    sceGuClearColor(FOG_COL);
    sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
    draw_sky(hy, frame);

    sceGumMatrixMode(GU_PROJECTION);
    sceGumLoadIdentity();
    sceGumPerspective(45.0f, 480.0f / 272.0f, 20.0f, 3500.0f);
    sceGumMatrixMode(GU_VIEW);
    sceGumLoadIdentity();
    sceGumLookAt(&eye, &ctr, &up);
    sceGumMatrixMode(GU_MODEL);
    sceGumLoadIdentity();

    sceGuEnable(GU_DEPTH_TEST);
    sceGuFog(260.0f, 1150.0f, FOG_COL);
    sceGuEnable(GU_FOG);

    // ---- mundo opaco com texturas ----
    sceGuEnable(GU_TEXTURE_2D);
    for (int t = 0; t < TX_WATER; t++) draw_sink(t);
    sceGuDisable(GU_TEXTURE_2D);

    // ---- personagens e tiros (so no jogo) ----
    Sink dyn = { (V3 *)sceGuGetMemory(DYN_MAX * sizeof(V3)), 0, DYN_MAX };
    Sink sh  = { (V3 *)sceGuGetMemory(64 * sizeof(V3)), 0, 64 };
    if (!backdrop) {
        if (foe.hp > 0) char3d(&dyn, &foe, foe_skin);
        if (me.hp > 0)  char3d(&dyn, &me, my_skin);
        g_emit = 1;
        for (int i = 0; i < MAX_BULLETS; i++) {
            Bullet *b = &bullets[i];
            if (!b->alive) continue;
            unsigned int c = (b->owner == 0) ? RGB(255, 232, 90) : RGB(255, 140, 50);
            box_o(&dyn, b->x, ARENA_H, b->y, b->dx / BULLET_SPEED, b->dy / BULLET_SPEED,
                  -5, 1.5f, 12.6f, 15.2f, -1.3f, 1.3f, c);
        }
        g_emit = 0;
        if (me.hp > 0)  shadow(&sh, &me);
        if (foe.hp > 0) shadow(&sh, &foe);
    }
    if (dyn.n >= 3) sceGumDrawArray(GU_TRIANGLES, V3_TYPE, dyn.n - (dyn.n % 3), 0, dyn.v);

    sceGuEnable(GU_BLEND);
    sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0);
    if (sh.n >= 3) sceGumDrawArray(GU_TRIANGLES, V3_TYPE, sh.n - (sh.n % 3), 0, sh.v);

    // ---- agua transparente com ondulacao ----
    sceGuDepthMask(1);
    sceGuEnable(GU_TEXTURE_2D);
    sceGuTexOffset(frame * 0.0009f, frame * 0.0006f);
    draw_sink(TX_WATER);
    sceGuTexOffset(0.0f, 0.0f);
    sceGuDisable(GU_TEXTURE_2D);
    sceGuDepthMask(0);

    sceGuDisable(GU_BLEND);
    sceGuDisable(GU_FOG);
    sceGuDisable(GU_DEPTH_TEST);
}


int main(void) {
    setup_callbacks();
    init_gu();

    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);

    build_world();                    // constroi o cenario 3D uma unica vez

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
            render_scene(frame, 1);       // fundo: camara a rodar a volta da ilha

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
            render_scene(frame, 1);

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
            render_scene(frame, 0);       // cenario 3D + personagens + tiros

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
