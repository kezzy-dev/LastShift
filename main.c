/* LAST SHIFT: Pier Nine - original PSP zombie survival game */
#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspctrl.h>
#include <pspdebug.h>
#include <pspgu.h>
#include <pspgum.h>
#include <pspaudiolib.h>
#include <psppower.h>
#include <malloc.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include "assets.h"

PSP_MODULE_INFO("LastShift", 0, 1, 0);
PSP_MAIN_THREAD_ATTR(THREAD_ATTR_USER | THREAD_ATTR_VFPU);
PSP_HEAP_SIZE_KB(-1024);

#define PI 3.14159265f
#define NZ 32
#define VF (GU_TEXTURE_32BITF | GU_NORMAL_32BITF | GU_VERTEX_32BITF | GU_TRANSFORM_3D)

typedef struct { float u, v, nx, ny, nz, x, y, z; } V;
typedef struct { V *v; int n; } Mesh;
typedef struct { unsigned c; short x, y, z, p; } P;
typedef struct {
    float x, z, y, vy, face, vx, vz, scale, girth, phase, hp, pose[10];
    int state, t, type, alive;
    unsigned skin, shirt, legs, hair;
} Actor;
typedef struct { const char *name; float reach, dmg; int dur, frames; unsigned col; } Weapon;

enum { IDLE, ATTACK, HEAVY, ROLL, HURT, DEAD };
enum { TITLE, PLAY, PAUSE, WIN, LOSE };

static const Weapon W[] = {
    {"Fists", 1.1f, 9, 0, 14, 0}, {"Boat Hook", 2.1f, 18, 30, 18, 0xff3a6a9a},
    {"Steel Pipe", 1.6f, 26, 24, 20, 0xff909090}, {"Fire Axe", 1.7f, 45, 16, 26, 0xff2020b0}};

/* kind: 1-3 weapon, 4 first aid */
static const struct { float x, z; int kind; } items[8] = {
    {-3,3,1}, {6,-2,2}, {-10,-8,3}, {11,9,4}, {-12,10,4}, {9,-12,1}, {2,12,2}, {-6,-13,4}};

static const struct { float x, z, w, h, d; unsigned c; } prop[] = {
    {0,-16.25f,33,4,.5f,0xff555a60}, {0,16.25f,33,1,.5f,0xff555a60},
    {-16.25f,0,.5f,4,32,0xff50555c}, {16.25f,0,.5f,4,32,0xff50555c},
    {-7,-4,.8f,4,.8f,0xff8a9098}, {7,-4,.8f,4,.8f,0xff8a9098},
    {-7,6,.8f,4,.8f,0xff8a9098}, {7,6,.8f,4,.8f,0xff8a9098},
    {-11,1,3,1.1f,1.2f,0xff3a5a8a}, {10,-8,3,1.1f,1.2f,0xff306a50},
    {2,4,2,.45f,.6f,0xff284860}, {-3,-7,2,.45f,.6f,0xff284860},
    {-15.4f,5,.9f,2,1.4f,0xff2828a0}, {-15.4f,7,.9f,2,1.4f,0xff905020},
    {11,13.5f,.3f,2.5f,5,0xff404848}, {12.5f,2,2,3,5,0}};
#define NP ((int)(sizeof prop / sizeof *prop))

static struct {
    int goal, cash, kills, meds, sel, follow, taken[8];
    struct { int kind, dur; } slot[3];
    float hp, ilkaHp, x, z;
} g;

static Actor hero, ilka, zed[NZ];
enum { TORSO, HEAD, HAIR, LONG, UARM, FARM, HAND, THIGH, SHIN, SHOE, ROD, PILLAR, POT, BUSH, TABLE, LEAF, NPART };
static Mesh discM, boxM, floorM, wallM, body[NPART][2];
static unsigned int __attribute__((aligned(16))) list[262144];
static int running = 1, mode = TITLE, frame, combo, comboT, hitstop, iframes, land, showMap;
static int cursor, saved, aiming;
static Mesh quadM;
static float camYaw, shake, stamina = 1;
static volatile int sfxHit, sfxGroan;

static int exit_cb(int a, int b, void *c) { running = 0; return 0; }
static int cb_thread(SceSize n, void *p) {
    sceKernelRegisterExitCallback(sceKernelCreateCallback("exit", exit_cb, NULL));
    sceKernelSleepThreadCB();
    return 0;
}

/* synthesized ambience, impacts and groans */
static void audio_cb(void *buf, unsigned int n, void *u) {
    static unsigned int rng = 1;
    static float lp, ph;
    short *s = buf;
    for (unsigned int i = 0; i < n; i++) {
        rng = rng * 1103515245u + 12345u;
        float noise = (float)((int)((rng >> 16) & 0x7fff) - 16384);
        lp += (noise - lp) * 0.02f;
        float v = lp * 0.25f;
        if (sfxHit > 0) { v += noise * sfxHit / 8000.0f; sfxHit--; }
        if (sfxGroan > 0) {
            ph += (70.0f + lp * 0.01f) / 44100.0f;
            if (ph > 1) ph -= 1;
            v += (ph - 0.5f) * sfxGroan / 6.0f;
            sfxGroan--;
        }
        s[2 * i] = s[2 * i + 1] = (short)v;
    }
}

static float rnd(float a, float b) { return a + (b - a) * (rand() / (float)RAND_MAX); }
static float turn(float a, float b, float k) { return a + atan2f(sinf(b - a), cosf(b - a)) * k; }

static Mesh loft(const float (*r)[4], int rings, int sides) {
    static const int q[6][2] = {{0,0},{1,0},{1,1},{0,0},{1,1},{0,1}};
    Mesh m = {0, (rings - 1) * sides * 6};
    V *o = m.v = memalign(16, m.n * sizeof(V));
    for (int i = 0; i < rings - 1; i++) for (int j = 0; j < sides; j++) for (int k = 0; k < 6; k++) {
        int a = i + q[k][0], b = j + q[k][1], up = a > 0 ? a - 1 : a, dn = a < rings - 1 ? a + 1 : a;
        float an = b * 2 * PI / sides, c = cosf(an), s = sinf(an), nr = r[up][0] - r[dn][0];
        float ny = (r[dn][1] + r[dn][2] - r[up][1] - r[up][2]) * .5f, l = sqrtf(nr * nr + ny * ny) + 1e-6f;
        *o++ = (V){(float)b / sides, (float)a / (rings - 1), c * nr / l, ny / l, s * nr / l,
                   c * r[a][1], r[a][0], s * r[a][2] + r[a][3]};
    }
    return m;
}
/* subdivided panel facing +z, so lighting works and the PSP does not cull it */
static Mesh grid(int nx, int ny, float w, float h) {
    static const int q[6][2] = {{0,0},{1,0},{1,1},{0,0},{1,1},{0,1}};
    Mesh m = {0, nx * ny * 6};
    V *o = m.v = memalign(16, m.n * sizeof(V));
    for (int y = 0; y < ny; y++) for (int x = 0; x < nx; x++) for (int k = 0; k < 6; k++) {
        float fx = (x + q[k][0]) / (float)nx, fy = (y + q[k][1]) / (float)ny;
        *o++ = (V){fx, 1 - fy, 0, 0, 1, (fx - .5f) * w, fy * h, 0};
    }
    return m;
}
static Mesh boxMesh(void) {
    static const int q[6] = {0, 1, 3, 0, 3, 2};
    Mesh m = {memalign(16, 36 * sizeof(V)), 36};
    V *o = m.v;
    for (int f = 0; f < 6; f++) for (int k = 0; k < 6; k++) {
        int ax = f / 2;
        float s = (f & 1) ? 1 : -1, p[3], n[3] = {0, 0, 0};
        n[ax] = s; p[ax] = s * .5f;
        p[(ax + 1) % 3] = (q[k] & 1) ? .5f : -.5f;
        p[(ax + 2) % 3] = (q[k] & 2) ? .5f : -.5f;
        *o++ = (V){q[k] & 1, q[k] >> 1, n[0], n[1], n[2], p[0], p[1] + .5f, p[2]};
    }
    return m;
}
static void tex(const void *p, int w, int h) { sceGuTexMode(GU_PSM_5650, 0, 0, 0); sceGuTexImage(0, w, h, w, p); }
static void tex4(const void *p, int w, int h) { sceGuTexMode(GU_PSM_4444, 0, 0, 0); sceGuTexImage(0, w, h, w, p); }
static void draw(const Mesh *m, float x, float y, float z, float sx, float sy, float sz, unsigned col) {
    ScePspFVector3 t = {x, y, z}, s = {sx, sy, sz};
    sceGumPushMatrix(); sceGumTranslate(&t); sceGumScale(&s);
    sceGuColor(col); sceGumDrawArray(GU_TRIANGLES, VF, m->n, 0, m->v);
    sceGumPopMatrix();
}
static void place(const Mesh *m, float x, float y, float z, float rx, float ry, unsigned col) {
    ScePspFVector3 t = {x, y, z};
    sceGumPushMatrix(); sceGumTranslate(&t); sceGumRotateY(ry); sceGumRotateX(rx);
    sceGuColor(col); sceGumDrawArray(GU_TRIANGLES, VF, m->n, 0, m->v);
    sceGumPopMatrix();
}
static void part(int p, int lod, unsigned c) { draw(&body[p][lod], 0, 0, 0, 1, 1, 1, c); }
static void arm(float x, float a, float b, int lod, unsigned up, unsigned fore, unsigned skin, int wpn) {
    ScePspFVector3 t = {x, .56f, 0}, k = {0, -.31f, 0};
    sceGumPushMatrix(); sceGumTranslate(&t); sceGumRotateX(a);
    tex(t_cloth, 64, 64); part(UARM, lod, up);
    sceGumTranslate(&k); sceGumRotateX(b); part(FARM, lod, fore);
    tex(t_grime, 64, 64); part(HAND, lod, skin);
    if (wpn > 0) {
        float wl = wpn == 1 ? 1.2f : .75f;
        sceGumTranslate(&k); sceGumRotateX(-1.4f);
        draw(&body[ROD][0], 0, .1f, 0, .03f, wl, .03f, W[wpn].col);
        if (wpn == 3) draw(&boxM, 0, -wl + .1f, .08f, .04f, .18f, .22f, W[wpn].col);
    }
    sceGumPopMatrix();
}
static void leg(float x, float a, float b, int lod, unsigned c) {
    ScePspFVector3 t = {x, .92f, 0}, k = {0, -.45f, 0};
    sceGumPushMatrix(); sceGumTranslate(&t); sceGumRotateX(a);
    tex(t_cloth, 64, 64); part(THIGH, lod, c);
    sceGumTranslate(&k); sceGumRotateX(b); part(SHIN, lod, c);
    tex(t_grime, 64, 64); part(SHOE, lod, 0xff343440);
    sceGumPopMatrix();
}
static void flat(float x, float y, float z, float sx, float sz, unsigned col) {
    ScePspFVector3 t = {x, y, z + sz * .5f}, s = {sx, 1, sz};
    sceGumPushMatrix(); sceGumTranslate(&t); sceGumScale(&s); sceGumRotateX(-PI / 2);
    sceGuColor(col); sceGumDrawArray(GU_TRIANGLES, VF, quadM.n, 0, quadM.v);
    sceGumPopMatrix();
}
/* translucent textured decals: add = 1 for neon glow, 0 for shadows */
static void fx(int on, int add) {
    if (on) {
        sceGuDisable(GU_LIGHTING); sceGuEnable(GU_BLEND); sceGuDepthMask(GU_TRUE);
        if (add) sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_FIX, 0, 0xffffff);
        else sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0);
        tex4(t_glow, 32, 32); sceGuTexFunc(GU_TFX_MODULATE, GU_TCC_RGBA);
    } else {
        sceGuTexFunc(GU_TFX_MODULATE, GU_TCC_RGB); sceGuDepthMask(GU_FALSE);
        sceGuDisable(GU_BLEND); sceGuEnable(GU_LIGHTING);
    }
}
static void drawActor(const Actor *a, int wpn, float dist) {
    const float *p = a->pose;
    ScePspFVector3 t = {a->x, a->y + fabsf(a->pose[0] - a->pose[2]) * .03f, a->z}, s = {a->scale * a->girth, a->scale, a->scale * a->girth};
    ScePspFVector3 hip = {0, .9f, 0}, up = {0, .5f, 0}, dn = {0, -.5f, 0}, neck = {0, .92f, 0};
    int lod = dist > 8, z = a >= zed && a < zed + NZ, style = (a->hair + (a->shirt >> 8)) % 3;
    if (a == &ilka) style = 1;
    fx(1, 0); flat(a->x, .015f, a->z, 1.2f * a->scale, 1.2f * a->scale, 0xe0000000); fx(0, 0);
    tex(t_grime, 64, 64);
    sceGumPushMatrix(); sceGumTranslate(&t); sceGumRotateY(a->face);
    if (a->state == DEAD) {
        float f = a->t / 22.0f; if (f > 1) f = 1;
        ScePspFVector3 lift = {0, f * .15f, 0};
        sceGumTranslate(&lift); sceGumRotateX(-f * f * PI / 2);
    }
    if (a->state == ROLL) { sceGumTranslate(&up); sceGumRotateX(a->t / 18.0f * 2 * PI); sceGumTranslate(&dn); }
    sceGumScale(&s);
    leg(-.095f, p[0], p[1], lod, a->legs);
    leg(.095f, p[2], p[3], lod, a->legs);
    sceGumPushMatrix(); sceGumTranslate(&hip); sceGumRotateY(p[9]); sceGumRotateX(p[8]);
    tex(z && (a->shirt & 0x10) ? t_gcloth : t_cloth, 64, 64); part(TORSO, lod, a->shirt);
    sceGumPushMatrix(); sceGumTranslate(&neck);
    tex(z ? t_zface : t_face, 128, 64); part(HEAD, lod, a->skin);
    tex(t_grime, 64, 64);
    if (!z || style != 2) part(style == 1 ? LONG : HAIR, lod, a->hair);
    sceGumPopMatrix();
    unsigned fore = (a->shirt & 0x100) ? a->shirt : a->skin;
    if (!z || (a - zed) % 9 != 4) arm(-.245f, p[4], p[5], lod, a->shirt, fore, a->skin, 0);
    arm(.245f, p[6], p[7], lod, a->shirt, fore, a->skin, wpn);
    sceGumPopMatrix();
    sceGumPopMatrix();
}
static void shops(unsigned c) {
    for (int i = 0; i < 12; i++) {
        int k = i & 7;
        float p = -12 + 8 * (i % 4);
        tex(k < 4 ? t_shops : t_shops2, 256, 512);
        sceGuTexOffset(0, (k & 3) * .25f);
        if (i < 4) place(&wallM, p, 0, -16, 0, 0, c);
        else if (i < 8) place(&wallM, 16, 0, p, 0, -PI / 2, c);
        else place(&wallM, -16, 0, p, 0, PI / 2, c);
    }
}
static void mall(void) {
    static const unsigned neon[] = {0x60ffd080, 0x60c040ff, 0x6030a0ff, 0x6080ff60};
    ScePspFVector3 mirror = {1, -1, 1};
    sceGuDisable(GU_LIGHTING);
    sceGuTexScale(1, .25f);
    sceGumPushMatrix(); sceGumScale(&mirror); shops(0xff909090); sceGumPopMatrix();
    shops(0xffe0e0e0);
    sceGuTexOffset(0, 0);
    sceGuEnable(GU_LIGHTING);
    tex(t_floor, 128, 128); sceGuTexScale(8, 8); /* polished floor over the reflection */
    sceGuEnable(GU_BLEND); sceGuBlendFunc(GU_ADD, GU_FIX, GU_FIX, 0xd0d0d0, 0x505050);
    place(&floorM, 0, 0, 16, -PI / 2, 0, 0xffffffff);
    sceGuDisable(GU_BLEND);
    tex(t_ceil, 64, 64);
    place(&floorM, 0, 4, -16, PI / 2, 0, 0xffd0d0d0);
    sceGuTexScale(1, 1);
    fx(1, 1);
    for (int i = 0; i < 4; i++) {
        float p = -12 + 8 * i;
        flat(p, .02f, -14, 7, 4, neon[i]);
        draw(&quadM, p, 2.5f, -15.7f, 7, 1.5f, 1, neon[i]);
        flat(14, .02f, p, 4, 7, neon[(i + 1) & 3]);
        flat(-14, .02f, p, 4, 7, neon[(i + 2) & 3]);
    }
    flat(-10, .025f, 10, 9, 7, 0x5040b0ff);
    fx(0, 0);
    tex(t_grime, 64, 64);
    for (int i = -16; i <= 16; i += 8) {
        draw(&body[PILLAR][0], i, 0, -15.8f, 1, 1, 1, 0xff9098a0);
        draw(&body[PILLAR][0], 15.8f, 0, i, 1, 1, 1, 0xff9098a0);
        draw(&body[PILLAR][0], -15.8f, 0, i, 1, 1, 1, 0xff9098a0);
    }
    for (int i = -15; i <= 15; i += 2) { /* balcony rail */
        draw(&body[ROD][0], i, 1.05f, 16, .05f, 1.05f, .05f, 0xffb0b8c0);
        draw(&boxM, i, 1.02f, 16, 2, .08f, .1f, 0xff506880);
    }
    for (int i = 4; i < NP; i++) {
        float x = prop[i].x, z = prop[i].z, w = prop[i].w, h = prop[i].h, d = prop[i].d;
        unsigned c = prop[i].c;
        if (i < 8) draw(&body[PILLAR][0], x, 0, z, 1.5f, 1, 1.5f, 0xffa8b0b8);
        else if (i == 10 || i == 11) { /* slatted bench */
            for (int s = 0; s < 3; s++) {
                draw(&boxM, x, .42f, z - .2f + s * .2f, w, .05f, .15f, 0xff3a6a9a);
                draw(&boxM, x, .55f + s * .15f, z - .32f, w, .1f, .05f, 0xff3a6a9a);
            }
            for (int s = -1; s <= 1; s += 2) draw(&boxM, x + s * .85f, 0, z, .08f, .45f, .55f, 0xff303438);
        } else if (i == NP - 1) { /* escalator */
            for (int s = 0; s < 12; s++) {
                float sy = s * .26f, sz = z + 2.3f - s * .42f;
                draw(&boxM, x, 0, sz, 1.5f, sy + .2f, .4f, (s & 1) ? 0xff808890 : 0xff606870);
                for (int e = -1; e <= 1; e += 2) {
                    draw(&boxM, x + e * .82f, 0, sz, .1f, sy + .85f, .42f, 0xff605040);
                    draw(&boxM, x + e * .82f, sy + .85f, sz, .16f, .09f, .46f, 0xff181818);
                }
            }
        } else {
            draw(&boxM, x, 0, z, w, h, d, c);
            draw(&boxM, x, h, z, w + .12f, .07f, d + .12f, 0xffc0c8d0);
            if (i < 10) { /* kiosk posts and striped awning */
                for (int e = -1; e <= 1; e += 2) draw(&body[ROD][0], x + e * w * .45f, 2.3f, z, .04f, 1.2f, .04f, 0xffb0b0b0);
                for (int s = 0; s < 8; s++) draw(&boxM, x - w / 2 + (s + .5f) * w / 8, 2.3f, z, w / 8, .14f, d + .5f, (s & 1) ? 0xffd0d8e0 : 0xff3030a0);
            }
        }
    }
    for (int i = -12; i <= 12; i += 6) { /* planters, bins, litter */
        draw(&body[POT][0], i, 0, 10, 1, 1, 1, 0xff486890);
        for (int l = 0; l < 9; l++)
            place(&body[LEAF][0], i, .5f, 10, .3f + (l % 3) * .4f, l * .7f, (l & 1) ? 0xff38904a : 0xff2c6838);
        draw(&body[POT][0], i + .8f, 0, 10, .5f, 1.4f, .5f, 0xff505860);
        draw(&boxM, i * .9f + 1, 0, -i * .5f, .4f, .015f, .3f, 0xffd0e0e8);
        draw(&boxM, i * .7f - 2, 0, i * .4f + 1, .12f, .02f, .5f, 0xffc0b8a0);
    }
    for (int i = 0; i < 3; i++) { /* food court */
        float x = -12.5f + 2.6f * i, z = 9 + (i & 1) * 2;
        draw(&body[TABLE][0], x, 0, z, 1, 1, 1, 0xffd0d8e0);
        for (int e = -1; e <= 1; e += 2) {
            draw(&body[TABLE][0], x + e * .8f, 0, z, .55f, .6f, .55f, 0xff2838b0);
            draw(&boxM, x + e * 1.05f, .45f, z, .07f, .55f, .5f, 0xff2838b0);
        }
        draw(&boxM, x + .1f, .8f, z, .35f, .03f, .25f, 0xff3060b0);
        draw(&body[ROD][0], x - .15f, 1, z + .1f, .05f, .2f, .05f, 0xff2020d0);
    }
}
static void blend(Actor *a, const float *t, float k) {
    for (int i = 0; i < 10; i++) a->pose[i] += (t[i] - a->pose[i]) * k;
}

static void gait(float *p, float ph, float amp) {
    float s = sinf(ph), c = cosf(ph);
    p[0] = -s * .7f * amp;
    p[2] = s * .7f * amp;
    p[1] = (c > 0 ? c : 0) * 1.2f * amp;
    p[3] = (c < 0 ? -c : 0) * 1.2f * amp;
    p[4] = s * .55f * amp;
    p[6] = -s * .55f * amp;
    p[5] = p[7] = -.15f - .7f * amp;
    p[8] = .14f * amp;
    p[9] = s * .12f * amp;
}

static void collide(float *x, float *z, float r) {
    for (int i = 0; i < NP; i++) {
        float dx = *x - prop[i].x, dz = *z - prop[i].z;
        float ox = prop[i].w / 2 + r - fabsf(dx), oz = prop[i].d / 2 + r - fabsf(dz);
        if (ox > 0 && oz > 0) {
            if (ox < oz) *x += dx < 0 ? -ox : ox;
            else *z += dz < 0 ? -oz : oz;
        }
    }
}

/* type 0 shambler, 1 runner, 2 heavy, 3 boss */
static void spawn(Actor *a, int type) {
    static const unsigned shirt[] = {0xff30384a, 0xff5a4636, 0xff3c5a3c, 0xff2a2a66, 0xff808080, 0xff2a6a90};
    static const unsigned skin[] = {0xff6a8a7a, 0xff5a7a6a, 0xff788898, 0xff405848};
    static const unsigned hair[] = {0xff101010, 0xff203048, 0xff606870, 0xff206090};
    memset(a, 0, sizeof *a);
    do { a->x = rnd(-15, 15); a->z = rnd(-15, 15); } while (hypotf(a->x - hero.x, a->z - hero.z) < 9);
    a->type = type;
    a->alive = 1;
    a->face = rnd(-PI, PI);
    a->phase = rnd(0, 6);
    a->scale = type == 3 ? 1.6f : type == 2 ? 1.18f : rnd(.9f, 1.07f);
    a->girth = type >= 2 ? 1.35f : rnd(.82f, 1.18f);
    a->hp = type == 3 ? 420 : type == 2 ? 90 : type == 1 ? 30 : 45;
    a->shirt = type == 3 ? 0xff1a4a9a : shirt[rand() % 6];
    a->legs = shirt[rand() % 4];
    a->skin = skin[rand() % 4];
    a->hair = hair[rand() % 4];
}

static void reset(void) {
    memset(&g, 0, sizeof g);
    g.hp = g.ilkaHp = 100;
    memset(&hero, 0, sizeof hero);
    hero.scale = hero.girth = 1;
    hero.z = 8;
    hero.face = PI;
    hero.shirt = 0xff384858; hero.legs = 0xff302820; hero.skin = 0xff8aaad8; hero.hair = 0xff182038;
    ilka = hero;
    ilka.x = -13; ilka.z = -13; ilka.scale = .95f;
    ilka.shirt = 0xff20a0c0; ilka.hair = 0xff3060a0;
    for (int i = 0; i < NZ; i++) spawn(&zed[i], i % 7 == 6 ? 2 : i % 4 == 3 ? 1 : 0);
    camYaw = PI;
    combo = comboT = hitstop = iframes = land = 0;
    stamina = 1;
}

static void save(void) {
    FILE *f = fopen("save.bin", "wb");
    if (!f) return;
    g.x = hero.x; g.z = hero.z;
    fwrite(&g, sizeof g, 1, f);
    fclose(f);
}

static int load(void) {
    FILE *f = fopen("save.bin", "rb");
    if (!f) return 0;
    reset();
    int ok = fread(&g, sizeof g, 1, f) == 1;
    fclose(f);
    if (!ok) { reset(); return 0; }
    hero.x = g.x; hero.z = g.z;
    if (g.follow) { ilka.x = g.x + 1; ilka.z = g.z; }
    if (g.ilkaHp <= 0) ilka.state = DEAD;
    if (g.goal == 2) { spawn(&zed[0], 3); }
    return 1;
}

static void hurt(float dmg) {
    if (iframes || hero.state == ROLL) return;
    g.hp -= dmg;
    hero.state = HURT; hero.t = 0;
    iframes = 35; shake = .18f; sfxHit = 2500;
}

static void strike(int heavy) {
    int w = g.slot[g.sel].kind, any = 0;
    float fx = sinf(hero.face), fz = cosf(hero.face);
    for (int i = 0; i < NZ; i++) {
        Actor *a = &zed[i];
        if (!a->alive || a->state == DEAD) continue;
        float dx = a->x - hero.x, dz = a->z - hero.z, d = hypotf(dx, dz) + .001f;
        if (d > W[w].reach + a->scale - 1 || (dx * fx + dz * fz) / d < (heavy ? .1f : .5f)) continue;
        int finisher = heavy || combo == 2;
        a->hp -= W[w].dmg * (heavy ? 1.8f : combo == 2 ? 1.5f : 1);
        if (a->hp <= 0) { a->state = DEAD; a->t = 0; g.kills++; g.cash += 5 + a->type * 10; }
        else if (a->type != 3 || heavy) { a->state = HURT; a->t = 0; }
        float push = (finisher ? .28f : .1f) / a->scale;
        a->vx = dx / d * push; a->vz = dz / d * push;
        any = 1;
    }
    if (!any) return;
    hitstop = heavy ? 6 : 3;
    shake = heavy ? .2f : .08f;
    sfxHit = heavy ? 4500 : 2800;
    if (w && --g.slot[g.sel].dur <= 0) g.slot[g.sel].kind = 0;
}

static void updateHero(const SceCtrlData *pad, unsigned press) {
    float lx = (pad->Lx - 128) / 127.0f, ly = (pad->Ly - 128) / 127.0f;
    float mag = hypotf(lx, ly), T[10] = {0};
    float k = .25f;
    int w = g.slot[g.sel].kind;
    if (mag < .3f) mag = 0;
    if (iframes) iframes--;
    if (comboT) comboT--;
    hero.t++;

    if ((press & PSP_CTRL_SQUARE) && (hero.state == IDLE ||
        (hero.state == ATTACK && hero.t > W[w].frames * 2 / 3))) {
        int heavy = (pad->Buttons & PSP_CTRL_LTRIGGER) != 0;
        combo = ((comboT || hero.state == ATTACK) && !heavy) ? (combo + 1) % 3 : 0;
        hero.state = heavy ? HEAVY : ATTACK;
        hero.t = 0;
    }
    if ((press & PSP_CTRL_CIRCLE) && hero.state == IDLE && stamina > .2f) {
        hero.state = ROLL; hero.t = 0; stamina -= .2f;
    }
    if ((press & PSP_CTRL_CROSS) && hero.y == 0 && hero.state == IDLE) hero.vy = .14f;

    int sprint = (pad->Buttons & PSP_CTRL_RTRIGGER) && stamina > 0 && mag > 0;
    if (hero.state == IDLE && mag > 0) {
        float fwd = -ly, sn = sinf(camYaw), cs = cosf(camYaw);
        float want = atan2f(sn * fwd - cs * lx, cs * fwd + sn * lx);
        hero.face = turn(hero.face, want, .25f);
        float sp = sprint ? .13f : mag < .75f ? .035f : .08f;
        hero.x += sinf(want) * sp; hero.z += cosf(want) * sp;
        hero.phase += sp * 3.2f;
        gait(T, hero.phase, sprint ? 1.25f : mag < .75f ? .5f : .85f);
    } else {
        T[8] = sinf(frame * .07f) * .025f;
        T[5] = T[7] = -.2f;
    }
    stamina += sprint ? -.006f : .004f;
    if (stamina < 0) stamina = 0;
    if (stamina > 1) stamina = 1;

    if (hero.state == ATTACK || hero.state == HEAVY) {
        int heavy = hero.state == HEAVY, len = W[w].frames * (heavy ? 2 : 1);
        float u = hero.t / (float)len, d = combo == 1 ? -1 : 1;
        if (u < .4f) { T[6] = -2.6f; T[7] = -1.3f; T[9] = -.6f * d; T[8] = -.12f; k = .3f; }
        else if (u < .65f) { T[6] = -.7f; T[7] = -.1f; T[9] = .7f * d; T[8] = .38f; k = .55f; }
        else { T[6] = .1f; T[7] = -.5f; T[9] = .25f * d; }
        if (heavy || combo == 2) { T[4] = T[6]; T[5] = T[7]; T[9] *= .4f; }
        T[0] = -.35f; T[1] = .3f; T[2] = .35f; T[3] = .2f;
        if (hero.t == len * 2 / 5) strike(heavy);
        if (hero.t >= len) { hero.state = IDLE; comboT = 18; }
    } else if (hero.state == ROLL) {
        T[0] = T[2] = -1.9f; T[1] = T[3] = 2.1f; T[4] = T[6] = -1.2f;
        T[5] = T[7] = -1.6f; T[8] = .9f; k = .4f;
        hero.x += sinf(hero.face) * .15f; hero.z += cosf(hero.face) * .15f;
        if (hero.t >= 18) hero.state = IDLE;
    } else if (hero.state == HURT) {
        T[8] = -.45f; T[4] = T[6] = .5f;
        if (hero.t > 14) hero.state = IDLE;
    }

    if (hero.vy != 0 || hero.y > 0) {
        hero.vy -= .011f; hero.y += hero.vy;
        T[0] = -.7f; T[1] = 1.2f; T[2] = -.2f; T[3] = .8f;
        if (hero.y <= 0) { hero.y = hero.vy = 0; land = 8; }
    } else if (land) {
        land--;
        T[0] = T[2] = -.6f; T[1] = T[3] = 1.1f; T[8] = .35f;
    }
    blend(&hero, T, k);
    collide(&hero.x, &hero.z, .3f);

    if (press & PSP_CTRL_LEFT) g.sel = (g.sel + 2) % 3;
    if (press & PSP_CTRL_RIGHT) g.sel = (g.sel + 1) % 3;
    if ((press & PSP_CTRL_DOWN) && g.meds && g.hp < 100) {
        g.meds--; g.hp = g.hp > 60 ? 100 : g.hp + 40;
    }
    if (press & PSP_CTRL_TRIANGLE) {
        for (int i = 0; i < 8; i++) {
            if (g.taken[i] || hypotf(items[i].x - hero.x, items[i].z - hero.z) > 1.2f) continue;
            int kind = items[i].kind;
            g.taken[i] = 1;
            if (kind == 4) g.meds++;
            else {
                for (int s = 0; s < 3; s++)
                    if (!g.slot[s].kind) { g.sel = s; break; }
                g.slot[g.sel].kind = kind;
                g.slot[g.sel].dur = W[kind].dur;
            }
            break;
        }
        if (!g.follow && ilka.state != DEAD && hypotf(ilka.x - hero.x, ilka.z - hero.z) < 1.8f) {
            g.follow = 1; g.goal = 1;
        }
    }
}

static void updateWorld(void) {
    float T[10] = {0};
    if (g.follow && ilka.state != DEAD) {
        float dx = hero.x - ilka.x, dz = hero.z - ilka.z, d = hypotf(dx, dz);
        if (d > 1.6f) {
            ilka.face = turn(ilka.face, atan2f(dx, dz), .2f);
            ilka.x += dx / d * .075f; ilka.z += dz / d * .075f;
            ilka.phase += .24f;
            gait(T, ilka.phase, .8f);
        }
        collide(&ilka.x, &ilka.z, .3f);
    } else T[8] = sinf(frame * .05f) * .04f;
    if (ilka.state == DEAD) ilka.t++;
    blend(&ilka, T, .25f);

    for (int i = 0; i < NZ; i++) {
        Actor *a = &zed[i];
        if (!a->alive) continue;
        float P2[10] = {0};
        float tx = hero.x, tz = hero.z;
        a->t++;
        if (a->state == DEAD) {
            blend(a, P2, .08f);
            if (a->t > 150) { if (a->type == 3) a->alive = 0; else spawn(a, rand() % 3); }
            continue;
        }
        if (g.follow && ilka.state != DEAD &&
            hypotf(ilka.x - a->x, ilka.z - a->z) < hypotf(tx - a->x, tz - a->z)) {
            tx = ilka.x; tz = ilka.z;
        }
        float dx = tx - a->x, dz = tz - a->z, d = hypotf(dx, dz) + .001f;
        a->x += a->vx; a->z += a->vz; a->vx *= .8f; a->vz *= .8f;
        if (a->state == HURT) {
            P2[8] = -.55f; P2[4] = P2[6] = -.7f; P2[1] = .6f; P2[9] = (i & 1) ? .5f : -.5f;
            if (a->t > 18) a->state = IDLE;
        } else if (a->state == ATTACK) {
            if (a->t < 20) { P2[4] = P2[6] = -2.3f; P2[8] = -.2f; }
            else { P2[4] = P2[6] = -.9f; P2[8] = .65f; }
            if (a->t == 22 && d < 1.3f * a->scale) {
                if (tx == hero.x && tz == hero.z) hurt(a->type == 3 ? 24 : 8);
                else if ((g.ilkaHp -= 10) <= 0) { ilka.state = DEAD; ilka.t = 0; g.follow = 0; }
            }
            if (a->t > 45) a->state = IDLE;
        } else if (d < 16 || a->type == 3) {
            a->face = turn(a->face, atan2f(dx, dz), .07f);
            float sp = a->type == 1 ? .055f : a->type == 3 ? .045f : .02f + (i % 5) * .002f;
            if (d < 1.1f * a->scale) { a->state = ATTACK; a->t = 0; }
            else { a->x += sinf(a->face) * sp; a->z += cosf(a->face) * sp; a->phase += sp * 4.5f; }
            gait(P2, a->phase, a->type == 1 ? 1.0f : .5f);
            P2[8] = .25f + (i % 3) * .1f;
            P2[9] += sinf(a->phase * .5f + i) * .2f;
            if (a->type != 1) {
                P2[4] = -1.4f + (i % 4) * .25f;
                P2[6] = -1.2f - (i % 3) * .2f;
                P2[5] = P2[7] = -.2f;
                if (i & 1) P2[1] *= .3f; /* dragging leg */
            }
            if (rand() % 1200 == 0) { a->state = HURT; a->t = 0; sfxGroan = 18000; }
        }
        blend(a, P2, .22f);
        for (int j = i + 1; j < NZ; j++) {
            Actor *b = &zed[j];
            if (!b->alive || b->state == DEAD) continue;
            float ex = b->x - a->x, ez = b->z - a->z, e2 = ex * ex + ez * ez;
            if (e2 < .36f && e2 > .0001f) {
                float e = sqrtf(e2), push = (.6f - e) * .25f / e;
                a->x -= ex * push; a->z -= ez * push;
                b->x += ex * push; b->z += ez * push;
            }
        }
        collide(&a->x, &a->z, .3f * a->scale);
    }

    if (g.goal == 1 && hypotf(hero.x - 13.5f, hero.z - 13.5f) < 3 &&
        (ilka.state == DEAD || hypotf(ilka.x - hero.x, ilka.z - hero.z) < 4)) {
        g.goal = 2;
        spawn(&zed[0], 3);
        sfxGroan = 40000;
    }
    if (g.goal == 2 && zed[0].type == 3 && zed[0].state == DEAD && zed[0].t > 60) mode = WIN;
    if (g.hp <= 0) mode = LOSE;
}

static void rect(int x, int y, int w, int h, unsigned c) {
    P *v = sceGuGetMemory(2 * sizeof(P));
    v[0] = (P){c, x, y, 0, 0};
    v[1] = (P){c, x + w, y + h, 0, 0};
    sceGuDrawArray(GU_SPRITES, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, 2, 0, v);
}

typedef struct { short u, v; unsigned c; short x, y, z, p; } Sp;
#define AMBER 0xff30a0f0
#define WHITE 0xffe8ecf0
#define PANEL 0xb0100c0a
static void print(int x, int y, int sc, unsigned col, const char *s) {
    int n = strlen(s);
    if (!n) return;
    Sp *v = sceGuGetMemory(n * 2 * sizeof(Sp));
    for (int i = 0; i < n; i++) {
        int c = toupper((unsigned char)s[i]) - 32;
        if (c < 0 || c > 63) c = 0;
        int u = (c % 16) * 8, t = (c / 16) * 12, px = x + i * 7 * sc;
        v[2 * i] = (Sp){u, t, col, px, y, 0, 0};
        v[2 * i + 1] = (Sp){u + 8, t + 12, col, px + 8 * sc, y + 12 * sc, 0, 0};
    }
    sceGuEnable(GU_TEXTURE_2D); tex4(t_font, 128, 64);
    sceGuTexFunc(GU_TFX_MODULATE, GU_TCC_RGBA);
    sceGuDrawArray(GU_SPRITES, GU_TEXTURE_16BIT | GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, n * 2, 0, v);
    sceGuDisable(GU_TEXTURE_2D);
}
static void label(int x, int y, int sc, unsigned col, const char *s) {
    print(x + 1, y + 1, sc, 0xff000000, s);
    print(x, y, sc, col, s);
}
static void menu(int x, int y, const char *const *item, int n) {
    for (int i = 0; i < n; i++) {
        if (i == cursor) { rect(x, y + i * 22, 156, 18, 0xe01868b8); rect(x, y + i * 22, 4, 18, WHITE); }
        label(x + 12, y + 3 + i * 22, 1, i == cursor ? WHITE : 0xff909498, item[i]);
    }
}
static void ui(void) {
    static const char *goal[] = {"Find Ilka - north stalls", "Get Ilka to security", "Put down the Stevedore"};
    static const char *const title[] = {"NEW SHIFT", "CONTINUE"}, *const pause[] = {"RESUME", "SAVE GAME", "QUIT TO TITLE"};
    char b[48];
    sceGuEnable(GU_BLEND);
    sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0);
    if (mode == PLAY) {
        rect(8, 8, 200, 32, PANEL); rect(8, 8, 3, 32, AMBER);
        label(16, 11, 1, AMBER, "OBJECTIVE"); label(16, 25, 1, WHITE, goal[g.goal]);
        rect(8, 220, 176, 46, PANEL); rect(8, 220, 3, 46, AMBER);
        label(16, 223, 1, WHITE, "VOSS");
        snprintf(b, sizeof b, "$%d  KO %d", g.cash, g.kills); label(80, 223, 1, AMBER, b);
        for (int i = 0; i < 10; i++)
            rect(16 + i * 16, 238, 14, 8, g.hp > i * 10 ? (g.hp < 30 ? 0xff2020f0 : 0xff3434b0) : 0xff282828);
        rect(16, 248, (int)(stamina * 158), 2, 0xffa0b0a8);
        snprintf(b, sizeof b, "MEDKIT x%d", g.meds); label(16, 252, 1, 0xffb0b4b8, b);
        label(362, 208, 1, WHITE, W[g.slot[g.sel].kind].name);
        for (int s = 0; s < 3; s++) {
            int x = 362 + s * 37, k = g.slot[s].kind;
            rect(x, 224, 34, 34, s == g.sel ? AMBER : 0xff484440);
            rect(x + 2, 226, 30, 30, 0xf0181410);
            if (!k) continue;
            rect(x + 4, 240, 26, 3, W[k].col);
            if (k == 1) rect(x + 27, 240, 3, 10, W[k].col);
            if (k == 2) { rect(x + 4, 238, 4, 7, WHITE); rect(x + 26, 238, 4, 7, WHITE); }
            if (k == 3) rect(x + 22, 232, 8, 11, 0xff3030c0);
            rect(x + 2, 260, 30 * g.slot[s].dur / W[k].dur, 3, AMBER);
        }
        int ms = showMap ? 4 : 2, mx = 470 - 16 * ms, my = 10 + 16 * ms;
        rect(mx - 16 * ms - 2, my - 16 * ms - 2, 32 * ms + 4, 32 * ms + 4, 0xff585450);
        rect(mx - 16 * ms, my - 16 * ms, 32 * ms, 32 * ms, 0xf0181410);
        for (int i = 0; i < NZ; i++)
            if (zed[i].alive && zed[i].state != DEAD)
                rect(mx - (int)(zed[i].x * ms), my - (int)(zed[i].z * ms), 2, 2, 0xff3030c0);
        rect(mx - (int)(13.5f * ms), my - (int)(13.5f * ms), 4, 4, 0xff40c060);
        rect(mx - (int)(ilka.x * ms), my - (int)(ilka.z * ms), 3, 3, 0xff20c0e0);
        rect(mx - (int)(hero.x * ms), my - (int)(hero.z * ms), 3, 3, WHITE);
    } else if (mode == TITLE) {
        rect(0, 0, 190, 272, 0xd00c0806); rect(190, 0, 2, 272, AMBER);
        label(20, 34, 4, WHITE, "LAST"); label(20, 82, 4, WHITE, "SHIFT");
        label(22, 134, 1, AMBER, "P I E R   N I N E");
        menu(16, 170, title, 2);
        label(20, 250, 1, 0xff808488, "X  SELECT");
    } else if (mode == PAUSE) {
        rect(0, 0, 480, 272, 0xa0080604); rect(150, 56, 180, 160, 0xf0100c0a); rect(150, 56, 180, 3, AMBER);
        label(198, 70, 2, WHITE, "PAUSED");
        menu(162, 110, pause, 3);
        if (saved) { saved--; label(208, 196, 1, AMBER, "SAVED"); }
    } else {
        rect(0, 0, 480, 272, 0xd0080604); rect(60, 118, 360, 2, AMBER);
        label(mode == LOSE ? 114 : 100, 80, 2, WHITE, mode == LOSE ? "YOUR SHIFT IS OVER" :
              ilka.state != DEAD ? "DAWN - TWO WALKED OUT" : "DAWN - YOU LEFT ALONE");
        snprintf(b, sizeof b, "INFECTED DOWN  %d", g.kills); label(170, 140, 1, WHITE, b);
        label(188, 200, 1, AMBER, "PRESS START");
    }
    sceGuDisable(GU_BLEND);
}
static void light(int n, float x, float y, float z, unsigned col, float quad) {
    ScePspFVector3 p = {x, y, z};
    sceGuLight(n, GU_POINTLIGHT, GU_DIFFUSE, &p);
    sceGuLightColor(n, GU_DIFFUSE, col);
    sceGuLightAtt(n, .6f, 0, quad);
}

static void render(void) {
    float yaw = mode == TITLE ? frame * .004f : camYaw;
    float fx = sinf(yaw), fz = cosf(yaw);
    static float sx, sz, aim;
    aim += (aiming - aim) * .15f;
    float back = 4.6f - 1.6f * aim;
    float cx = hero.x - fx * back - fz * .7f * aim, cz = hero.z - fz * back + fx * .7f * aim;
    collide(&cx, &cz, .25f); /* keep the lens out of props */
    sx += (cx - sx) * .3f; sz += (cz - sz) * .3f; cx = sx; cz = sz;
    cx = fminf(15.6f, fmaxf(-15.6f, cx));
    cz = fminf(15.6f, fmaxf(-15.6f, cz));
    ScePspFVector3 eye = {cx + rnd(-shake, shake), 2.9f + rnd(-shake, shake), cz};
    ScePspFVector3 at = {hero.x + fx, 1.1f, hero.z + fz}, upv = {0, 1, 0};

    sceGuStart(GU_DIRECT, list);
    sceGuClearColor(0xff1c1614);
    sceGuClearDepth(0);
    sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
    sceGumMatrixMode(GU_PROJECTION);
    sceGumLoadIdentity();
    sceGumPerspective(62, 16.0f / 9.0f, .5f, 60);
    sceGumMatrixMode(GU_VIEW);
    sceGumLoadIdentity();
    sceGumLookAt(&eye, &at, &upv);
    sceGumMatrixMode(GU_MODEL);
    sceGumLoadIdentity();

    sceGuEnable(GU_DEPTH_TEST);
    sceGuEnable(GU_FOG);
    sceGuFog(7, 26, 0xff1c1614);
    sceGuEnable(GU_LIGHTING);
    sceGuAmbient(0xff403834);
    for (int i = 0; i < 4; i++) sceGuEnable(GU_LIGHT0 + i);
    /* flashlight, emergency beacon, neon, broken tube */
    light(0, hero.x + sinf(hero.face) * 2, 1.8f, hero.z + cosf(hero.face) * 2, 0xffb0d8f0, .12f);
    light(1, 13, 2.5f, 13, (frame / 15) & 1 ? 0xff30ff60 : 0xff108030, .05f);
    light(2, -12, 3, 0, 0xffd0a020, .04f);
    light(3, 4, 3.2f, -10, rand() % 12 ? 0xffc0c0c0 : 0xff202020, .05f);

    sceGuEnable(GU_TEXTURE_2D);
    sceGuTexMode(GU_PSM_5650, 0, 0, 0);
    sceGuTexFunc(GU_TFX_MODULATE, GU_TCC_RGB);
    sceGuTexFilter(GU_LINEAR, GU_LINEAR);
    sceGuTexWrap(GU_REPEAT, GU_REPEAT);
    sceGuTexScale(1, 1);
    sceGuTexOffset(0, 0);
    mall();
    for (int i = 0; i < 8; i++) {
        if (g.taken[i]) continue;
        int k = items[i].kind;
        if (k == 4) draw(&boxM, items[i].x, .1f, items[i].z, .4f, .25f, .3f, 0xff3030e0);
        else draw(&boxM, items[i].x, .06f, items[i].z, .1f, .08f, k == 1 ? 1.3f : .8f, W[k].col);
    }

    drawActor(&hero, g.slot[g.sel].kind, 4);
    drawActor(&ilka, 0, hypotf(ilka.x - cx, ilka.z - cz));
    for (int i = 0; i < NZ; i++) {
        Actor *a = &zed[i];
        float dx = a->x - cx, dz = a->z - cz, d = hypotf(dx, dz);
        if (!a->alive || d > 25 || dx * fx + dz * fz < d * .45f - 1.5f) continue;
        if (a->state == DEAD)
            draw(&discM, a->x, .02f, a->z, .8f, 1, .8f, 0xff101050);
        drawActor(a, 0, d);
    }

    sceGuDisable(GU_LIGHTING);
    sceGuDisable(GU_TEXTURE_2D);
    sceGuDisable(GU_DEPTH_TEST);
    sceGuDisable(GU_FOG);
    ui();
    sceGuFinish();
    sceGuSync(0, 0);
}

int main(void) {
    SceUID th = sceKernelCreateThread("cb", cb_thread, 0x11, 0xFA0, 0, NULL);
    if (th >= 0) sceKernelStartThread(th, 0, NULL);
    scePowerSetClockFrequency(333, 333, 166);
    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);
    pspAudioInit();
    pspAudioSetChannelCallback(0, audio_cb, NULL);

    static const float r_TORSO[][4] = {{.7,.05,.05,0},{.65,.085,.07,0},{.59,.21,.1,0},{.5,.225,.13,.01},{.37,.18,.115,.005},{.24,.145,.095,0},{.1,.17,.115,0},{-.02,.15,.1,0},{-.07,.03,.03,0}};
    static const float r_HEAD[][4] = {{0,.01,.01,0},{-.02,.07,.08,0},{-.07,.108,.122,0},{-.13,.11,.125,0},{-.18,.095,.115,.008},{-.23,.065,.088,.018},{-.27,.025,.035,.02}};
    static const float r_HAIR[][4] = {{.018,.01,.01,-.01},{.002,.08,.09,-.012},{-.05,.122,.135,-.022},{-.1,.114,.112,-.042}};
    static const float r_LONG[][4] = {{.02,.01,.01,-.01},{0,.085,.095,-.012},{-.06,.128,.138,-.026},{-.18,.128,.1,-.065},{-.32,.1,.045,-.09}};
    static const float r_UARM[][4] = {{.045,.02,.02,0},{.01,.074,.07,0},{-.08,.063,.06,0},{-.2,.05,.05,0},{-.32,.043,.043,0}};
    static const float r_FARM[][4] = {{.02,.04,.04,0},{-.08,.052,.048,0},{-.2,.036,.033,0},{-.3,.026,.022,0}};
    static const float r_HAND[][4] = {{-.28,.024,.02,0},{-.32,.046,.024,.004},{-.37,.042,.022,.012},{-.41,.012,.012,.02}};
    static const float r_THIGH[][4] = {{.04,.05,.05,0},{0,.092,.095,0},{-.16,.08,.084,0},{-.36,.058,.062,0},{-.46,.055,.058,0}};
    static const float r_SHIN[][4] = {{.01,.056,.058,0},{-.11,.062,.07,-.012},{-.3,.042,.044,0},{-.42,.046,.048,0}};
    static const float r_SHOE[][4] = {{-.38,.045,.048,0},{-.42,.056,.08,.025},{-.455,.062,.115,.05},{-.475,.056,.11,.05},{-.476,.005,.005,.05}};
    static const float r_ROD[][4] = {{.02,.1,.1,0},{0,1.3,1.3,0},{-.16,1.2,1.2,0},{-.18,.8,.8,0},{-.97,.9,.9,0},{-1,.1,.1,0}};
    static const float r_PILLAR[][4] = {{4,.34,.34,0},{3.8,.34,.34,0},{3.7,.2,.2,0},{.4,.21,.21,0},{.3,.3,.3,0},{0,.32,.32,0}};
    static const float r_POT[][4] = {{.55,.01,.01,0},{.56,.42,.42,0},{.48,.45,.45,0},{0,.3,.3,0}};
    static const float r_BUSH[][4] = {{1.6,.01,.01,0},{1.4,.3,.28,.03},{1.2,.55,.5,-.04},{1.02,.3,.32,0},{.85,.52,.55,.05},{.55,.12,.12,0}};
    body[TORSO][0] = loft(r_TORSO, sizeof r_TORSO / 16, 10);
    body[TORSO][1] = loft(r_TORSO, sizeof r_TORSO / 16, 6);
    body[HEAD][0] = loft(r_HEAD, sizeof r_HEAD / 16, 10);
    body[HEAD][1] = loft(r_HEAD, sizeof r_HEAD / 16, 6);
    body[HAIR][0] = loft(r_HAIR, sizeof r_HAIR / 16, 10);
    body[HAIR][1] = loft(r_HAIR, sizeof r_HAIR / 16, 6);
    body[LONG][0] = loft(r_LONG, sizeof r_LONG / 16, 10);
    body[LONG][1] = loft(r_LONG, sizeof r_LONG / 16, 6);
    body[UARM][0] = loft(r_UARM, sizeof r_UARM / 16, 10);
    body[UARM][1] = loft(r_UARM, sizeof r_UARM / 16, 6);
    body[FARM][0] = loft(r_FARM, sizeof r_FARM / 16, 10);
    body[FARM][1] = loft(r_FARM, sizeof r_FARM / 16, 6);
    body[HAND][0] = loft(r_HAND, sizeof r_HAND / 16, 10);
    body[HAND][1] = loft(r_HAND, sizeof r_HAND / 16, 6);
    body[THIGH][0] = loft(r_THIGH, sizeof r_THIGH / 16, 10);
    body[THIGH][1] = loft(r_THIGH, sizeof r_THIGH / 16, 6);
    body[SHIN][0] = loft(r_SHIN, sizeof r_SHIN / 16, 10);
    body[SHIN][1] = loft(r_SHIN, sizeof r_SHIN / 16, 6);
    body[SHOE][0] = loft(r_SHOE, sizeof r_SHOE / 16, 10);
    body[SHOE][1] = loft(r_SHOE, sizeof r_SHOE / 16, 6);
    body[ROD][0] = loft(r_ROD, sizeof r_ROD / 16, 10);
    body[ROD][1] = loft(r_ROD, sizeof r_ROD / 16, 6);
    body[PILLAR][0] = loft(r_PILLAR, sizeof r_PILLAR / 16, 10);
    body[PILLAR][1] = loft(r_PILLAR, sizeof r_PILLAR / 16, 6);
    body[POT][0] = loft(r_POT, sizeof r_POT / 16, 10);
    body[POT][1] = loft(r_POT, sizeof r_POT / 16, 6);
    body[BUSH][0] = loft(r_BUSH, sizeof r_BUSH / 16, 10);
    body[BUSH][1] = loft(r_BUSH, sizeof r_BUSH / 16, 6);
    static const float r_TABLE[][4] = {{.78f,.01f,.01f,0},{.78f,.5f,.5f,0},{.72f,.5f,.5f,0},{.71f,.06f,.06f,0},{.04f,.06f,.06f,0},{0,.3f,.3f,0}};
    static const float r_LEAF[][4] = {{1.2f,.005f,.005f,.14f},{.9f,.09f,.012f,.05f},{.45f,.13f,.015f,0},{0,.02f,.02f,0}};
    body[TABLE][0] = loft(r_TABLE, 6, 10);
    body[LEAF][0] = loft(r_LEAF, 4, 6);
    quadM = grid(1, 1, 1, 1);
    static const float r_disc[][4] = {{0,0,0,0},{0,1,1,0}};
    discM = loft(r_disc, 2, 10);
    boxM = boxMesh();
    floorM = grid(32, 32, 32, 32);
    wallM = grid(8, 4, 8, 4);
    sceKernelDcacheWritebackAll();

    sceGuInit();
    sceGuStart(GU_DIRECT, list);
    sceGuDrawBuffer(GU_PSM_8888, (void *)0, 512);
    sceGuDispBuffer(480, 272, (void *)0x88000, 512);
    sceGuDepthBuffer((void *)0x110000, 512);
    sceGuOffset(2048 - 240, 2048 - 136);
    sceGuViewport(2048, 2048, 480, 272);
    sceGuDepthRange(65535, 0);
    sceGuScissor(0, 0, 480, 272);
    sceGuEnable(GU_SCISSOR_TEST);
    sceGuEnable(GU_CLIP_PLANES);
    sceGuDepthFunc(GU_GEQUAL);
    sceGuShadeModel(GU_SMOOTH);
    sceGuFinish();
    sceGuSync(0, 0);
    sceDisplayWaitVblankStart();
    sceGuDisplay(GU_TRUE);

    reset();
    unsigned old = 0, last = sceDisplayGetVcount();
    while (running) {
        SceCtrlData pad;
        sceCtrlReadBufferPositive(&pad, 1);
        unsigned press = pad.Buttons & ~old;
        old = pad.Buttons;
        frame++;

        aiming = mode == PLAY && (pad.Buttons & PSP_CTRL_LTRIGGER);
        if (mode == TITLE) {
            if (press & (PSP_CTRL_UP | PSP_CTRL_DOWN)) cursor = !cursor;
            if (press & (PSP_CTRL_START | PSP_CTRL_CROSS)) {
                if (!cursor) { reset(); mode = PLAY; }
                else if (load()) mode = PLAY;
                cursor = 0;
            }
        } else if (mode == PAUSE) {
            if (press & PSP_CTRL_UP) cursor = (cursor + 2) % 3;
            if (press & PSP_CTRL_DOWN) cursor = (cursor + 1) % 3;
            if (press & PSP_CTRL_START) mode = PLAY;
            else if (press & PSP_CTRL_CROSS) {
                if (!cursor) mode = PLAY;
                else if (cursor == 1) { save(); saved = 60; }
                else { mode = TITLE; cursor = 0; }
            }
        } else if (mode == PLAY) {
            if (press & PSP_CTRL_START) { mode = PAUSE; cursor = 0; }
            if (press & PSP_CTRL_SELECT) showMap = !showMap;
            if (hitstop) hitstop--;
            else { updateHero(&pad, press); updateWorld(); }
            float k = (pad.Buttons & PSP_CTRL_LTRIGGER) ? .2f : .035f;
            camYaw = turn(camYaw, hero.face, k);
        } else if (press & PSP_CTRL_START) { reset(); mode = TITLE; }
        shake *= .82f;

        render();
        while (sceDisplayGetVcount() - last < 2) sceDisplayWaitVblankStart(); /* 30 FPS cap */
        last = sceDisplayGetVcount();
        sceGuSwapBuffers();
    }
    sceGuTerm();
    sceKernelExitGame();
    return 0;
}
