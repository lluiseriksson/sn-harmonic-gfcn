/*
 * Zero-symmetry-trust 64-bit integer exhaustive verifier for S^3 probe X_28
 * (and F_4-24). Reads explicit rays, bases, per-ray weights, and per-pair
 * weights from stdin, enumerates EVERY 2^n raw subset bitmask via exact
 * branch-and-bound / full scan (NO group symmetry assumptions), and prints
 * the exact admissible mask count and exact maximum integer objective B_exact.
 *
 * Compilation: gcc -O3 -fopenmp verify_raw_masks_s3.c -o verify_raw_masks_s3
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <omp.h>

static int N, NB;
static uint32_t BASES[64];
static int64_t RW[32];
static int64_t PW[32][32];

int main(void) {
    if (scanf("%d %d", &N, &NB) != 2) return 1;
    if (N < 1 || N > 30 || NB < 1 || NB > 64) return 2;
    for (int b = 0; b < NB; b++) {
        uint32_t bm = 0;
        for (int j = 0; j < 4; j++) {
            int idx;
            if (scanf("%d", &idx) != 1) return 3;
            bm |= (1u << idx);
        }
        BASES[b] = bm;
    }
    for (int i = 0; i < N; i++) {
        if (scanf("%lld", (long long*)&RW[i]) != 1) return 4;
    }
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) PW[i][j] = 0;
    }
    int npairs;
    if (scanf("%d", &npairs) != 1) return 5;
    for (int p = 0; p < npairs; p++) {
        int i, j;
        long long w;
        if (scanf("%d %d %lld", &i, &j, &w) != 3) return 6;
        PW[i][j] = w;
        PW[j][i] = w;
    }

    uint64_t total_masks = 1ULL << N;
    uint64_t total_adm = 0;
    int64_t global_max = -9000000000000000000LL;
    uint32_t global_argmax = 0;
    int global_max_pop = 0;

    /* Split over the top 12 bits (4096 chunks) for exact OpenMP reduction */
    int hi_bits = (N > 12) ? 12 : 0;
    uint32_t n_chunks = 1u << hi_bits;
    uint32_t chunk_sz = 1u << (N - hi_bits);

    #pragma omp parallel
    {
        uint64_t loc_adm = 0;
        int64_t loc_max = -9000000000000000000LL;
        uint32_t loc_argmax = 0;
        int loc_max_pop = 0;

        #pragma omp for schedule(dynamic, 4)
        for (uint32_t ch = 0; ch < n_chunks; ch++) {
            uint32_t base_hi = ch << (N - hi_bits);
            /* Quick prune: if base_hi alone already contains a full basis, skip chunk */
            int skip = 0;
            for (int b = 0; b < NB; b++) {
                if ((base_hi & BASES[b]) == BASES[b]) { skip = 1; break; }
            }
            if (skip) continue;

            for (uint32_t lo = 0; lo < chunk_sz; lo++) {
                uint32_t m = base_hi | lo;
                int bad = 0;
                for (int b = 0; b < NB; b++) {
                    if ((m & BASES[b]) == BASES[b]) { bad = 1; break; }
                }
                if (bad) continue;
                loc_adm++;
                int pop = __builtin_popcount(m);
                if (pop > loc_max_pop) loc_max_pop = pop;

                int64_t val = 0;
                uint32_t t1 = m;
                while (t1) {
                    int i = __builtin_ctz(t1);
                    t1 &= t1 - 1;
                    val += RW[i];
                    uint32_t t2 = t1;
                    while (t2) {
                        int j = __builtin_ctz(t2);
                        t2 &= t2 - 1;
                        val += PW[i][j];
                    }
                }
                if (val > loc_max) {
                    loc_max = val;
                    loc_argmax = m;
                }
            }
        }
        #pragma omp critical
        {
            total_adm += loc_adm;
            if (loc_max > global_max) {
                global_max = loc_max;
                global_argmax = loc_argmax;
            }
            if (loc_max_pop > global_max_pop) global_max_pop = loc_max_pop;
        }
    }

    printf("TOTAL_MASKS %llu\n", (unsigned long long)total_masks);
    printf("ADMISSIBLE_MASKS %llu\n", (unsigned long long)total_adm);
    printf("MAX_POP %d\n", global_max_pop);
    printf("EXACT_B %lld\n", (long long)global_max);
    printf("ARGMAX_MASK %u\n", global_argmax);
    return 0;
}
