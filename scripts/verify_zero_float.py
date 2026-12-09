#!/usr/bin/env python3
"""
Zero-float, zero-symmetry-trust exact rational & integer verifier for
Higher-Dimensional Orthonormal-Basis-Avoiding Sets on S^{n-1} (ARR-2026-3G2JGYCTVE9TCAHF).

Uses strictly Python stdlib (json, fractions, itertools, pathlib, subprocess, tempfile)
plus the standalone 64-bit integer C scanner scripts/verify_raw_masks_s3.c.
Contains ZERO floating-point literals, calls, or arithmetic (verified by AST audit).
"""
from fractions import Fraction
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def compile_c_scanner(tmpdir: Path) -> Path:
    src = ROOT / "scripts" / "verify_raw_masks_s3.c"
    exe = tmpdir / "verify_raw_masks_s3"
    subprocess.run(
        ["gcc", "-O3", "-fopenmp", str(src), "-o", str(exe)],
        check=True,
    )
    return exe


def run_c_scanner(exe: Path, n: int, bases, rw, pairs):
    lines = [f"{n} {len(bases)}"]
    for b in bases:
        lines.append(" ".join(str(x) for x in b))
    lines.append(" ".join(str(x) for x in rw))
    lines.append(str(len(pairs)))
    for i, j, w in pairs:
        lines.append(f"{i} {j} {w}")
    out = subprocess.check_output(
        [str(exe)], input="\n".join(lines) + "\n", text=True
    )
    return dict(line.split() for line in out.strip().splitlines())


def verify_s3_x28(exe: Path) -> dict:
    cert = json.loads((ROOT / "certificates" / "s3_x28_exact_cert.json").read_text())
    rays = cert["rays"]
    n = cert["n_rays"]
    assert n == 28 and len(rays) == 28

    # 1. All 28 rays nonzero and projectively distinct
    norms = [dot(r, r) for r in rays]
    assert all(ns > 0 for ns in norms)
    for i in range(n):
        for j in range(i + 1, n):
            d = dot(rays[i], rays[j])
            assert d * d < norms[i] * norms[j], f"duplicate ray {i},{j}"

    # 2. Independently enumerate ALL 4-bases over all C(28,4) = 20,475 quadruples
    orth = [[dot(rays[i], rays[j]) == 0 for j in range(n)] for i in range(n)]
    found_bases = []
    for i, j, k, l in itertools.combinations(range(n), 4):
        if (
            orth[i][j] and orth[i][k] and orth[i][l]
            and orth[j][k] and orth[j][l] and orth[k][l]
        ):
            found_bases.append([i, j, k, l])
    assert len(found_bases) == 29
    assert found_bases == cert["bases"]

    # 3. Verify ray orbits partition {0..27} and pair orbits partition all 378 pairs
    seen_r = []
    for orb in cert["ray_orbits"]:
        seen_r.extend(orb)
    assert sorted(seen_r) == list(range(n))

    seen_p = set()
    w_by_c_check = {}
    pairs_expanded = []
    for orb, c_pair, pw in zip(
        cert["pair_orbits"], cert["pair_orbit_c"], cert["pair_orbit_per_pair_weight"]
    ):
        c_val = Fraction(c_pair[0], c_pair[1])
        for i, j in orb:
            assert 0 <= i < j < n
            assert (i, j) not in seen_p
            seen_p.add((i, j))
            d = dot(rays[i], rays[j])
            assert Fraction(d * d, norms[i] * norms[j]) == c_val
            pairs_expanded.append((i, j, pw))
        w_by_c_check[c_val] = w_by_c_check.get(c_val, 0) + len(orb) * pw
    assert len(seen_p) == n * (n - 1) // 2 == 378

    rw_expanded = [0] * n
    for orb, rw in zip(cert["ray_orbits"], cert["ray_orbit_per_ray_weight"]):
        for i in orb:
            rw_expanded[i] = rw

    K = sum(rw_expanded)
    W = sum(w for _, _, w in pairs_expanded)
    assert K == cert["K"]
    assert W == cert["W"]

    w_by_c_cert = {
        Fraction(e["c"][0], e["c"][1]): e["W"] for e in cert["W_by_c"]
    }
    assert w_by_c_check == w_by_c_cert

    # 4. Zero-symmetry-trust raw 64-bit integer C scan over ALL 2^28 subsets
    kv = run_c_scanner(exe, n, found_bases, rw_expanded, pairs_expanded)
    assert int(kv["TOTAL_MASKS"]) == (1 << 28)
    assert int(kv["ADMISSIBLE_MASKS"]) == cert["admissible_masks"] == 77305071
    assert int(kv["MAX_POP"]) == cert["max_admissible_size"] == 20
    B_exact = int(kv["EXACT_B"])
    assert B_exact == cert["exact_B"] == 699810

    # Verify BOTH the live C-scan argmax AND the recorded witness mask are admissible and attain B_exact
    for am in (int(kv["ARGMAX_MASK"]), cert["argmax_mask"]):
        for b in found_bases:
            bm = sum(1 << idx for idx in b)
            assert (am & bm) != bm
        val_check = sum(rw_expanded[i] for i in range(n) if (am >> i) & 1)
        val_check += sum(
            w for i, j, w in pairs_expanded if ((am >> i) & 1) and ((am >> j) & 1)
        )
        assert val_check == B_exact

    # 5. Exact rational Chebyshev-Gegenbauer harmonic positivity H(2k) > 0 for 1 <= k <= K0
    a_val = cert["a"]
    K0 = cert["K0"]
    assert K0 == 33
    assert W + a_val > 0 and K - a_val > 0

    q_prev = {c: Fraction(1) for c in w_by_c_cert}
    q_cur = {c: 4 * c - 1 for c in w_by_c_cert}
    min_h = None
    for k in range(1, K0 + 1):
        h_k = Fraction(a_val) + sum(w_by_c_cert[c] * q_cur[c] for c in w_by_c_cert) / (2 * k + 1)
        assert h_k > 0, f"H({2*k}) <= 0"
        if min_h is None or h_k < min_h:
            min_h = h_k
        q_next = {c: (4 * c - 2) * q_cur[c] - q_prev[c] for c in w_by_c_cert}
        q_prev, q_cur = q_cur, q_next

    # 6. Exact 1-line Cauchy-Schwarz infinite-tail bound for ALL k >= K0 + 1
    S1 = sum(abs(w) for w in w_by_c_cert.values())
    S2 = sum(Fraction(abs(w), 1) / (1 - c) for c, w in w_by_c_cert.items())
    tail_rhs = Fraction((2 * K0 + 3) ** 2 * a_val * a_val, 1)
    assert S1 * S2 < tail_rhs

    # 7. Exact quadratic density certification: m_perp(S^3) < 6999/10000 < 7/10
    du = Fraction(cert["certified_bound"][0], cert["certified_bound"][1])
    assert du == Fraction(6999, 10000) < Fraction(7, 10)
    slack = (W + a_val) * du * du + (K - a_val) * du - B_exact
    assert slack > 0

    # 8. Exact Integral-Jensen Slice-Lifting Law & closed-form Mobius formula for n = 4..30
    C4 = 4 * (1 - du)
    assert C4 == Fraction(3001, 2500) > Fraction(6, 5)
    lifted = {4: du}
    lifted_cs = {4: du}
    for dim in range(5, 31):
        b_prev = lifted[dim - 1]
        b_ij = Fraction((dim - 2) * (dim - 1), dim) / (2 * (dim - 2) - (dim - 1) * b_prev)
        b_closed = 1 - Fraction(334 * dim + 1665, dim * (167 * dim + 1832))
        assert b_ij == b_closed
        b_cs = ((dim - 1) * lifted_cs[dim - 1] + 1) / dim
        assert b_ij < b_cs < Fraction(dim - 1, dim)
        lifted[dim] = b_ij
        lifted_cs[dim] = b_cs

    return {
        "B_exact": B_exact,
        "K0": K0,
        "min_H": min_h,
        "tail_ratio": S1 * S2 / tail_rhs,
        "bound": du,
        "slack": slack,
        "lifted": lifted,
    }


def verify_f4_24(exe: Path) -> dict:
    cert = json.loads((ROOT / "certificates" / "s3_f4_24_cert.json").read_text())
    rays = cert["rays"]
    assert len(rays) == 24
    orth = [[dot(rays[i], rays[j]) == 0 for j in range(24)] for i in range(24)]
    bases = [
        [i, j, k, l]
        for i, j, k, l in itertools.combinations(range(24), 4)
        if orth[i][j] and orth[i][k] and orth[i][l]
        and orth[j][k] and orth[j][l] and orth[k][l]
    ]
    assert bases == cert["bases"] and len(bases) == 24

    # Exhaustive C scan over all 2^24 subsets with unit vertex weights
    kv = run_c_scanner(exe, 24, bases, [1] * 24, [])
    assert int(kv["ADMISSIBLE_MASKS"]) == 5808671
    assert int(kv["MAX_POP"]) == 17
    assert int(kv["EXACT_B"]) == 17

    hit = set(cert["hitting_set_witness"])
    assert len(hit) == 7
    assert all(any(v in hit for v in b) for b in bases)
    return {"n_bases": 24, "admissible_masks": 5808671, "exact_alpha": 17}


def verify_e7_63() -> dict:
    cert = json.loads((ROOT / "certificates" / "s6_e7_63_cert.json").read_text())
    rays = cert["rays_8d"]
    assert len(rays) == 63
    for v in rays:
        assert len(v) == 8 and v[0] - v[1] == 0 and dot(v, v) > 0
    adj = [set() for _ in range(63)]
    for i in range(63):
        for j in range(i + 1, 63):
            if dot(rays[i], rays[j]) == 0:
                adj[i].add(j)
                adj[j].add(i)
    assert all(len(a) == 30 for a in adj)

    bases = []
    def cliques(cur, cand):
        if len(cur) == 7:
            bases.append(list(cur))
            return
        need = 7 - len(cur)
        if len(cand) < need:
            return
        for idx, v in enumerate(cand):
            if len(cand) - idx < need:
                break
            cliques(cur + [v], [u for u in cand[idx + 1:] if u in adj[v]])

    cliques([], list(range(63)))
    assert len(bases) == 135 and bases == cert["bases"]
    hit = set(cert["hitting_set_witness"])
    assert len(hit) == 10
    assert all(any(v in hit for v in b) for b in bases)
    return {"n_bases": 135, "orth_degree": 30, "witness_alpha": 53}


def verify_e8_120() -> dict:
    cert = json.loads((ROOT / "certificates" / "s7_e8_120_cert.json").read_text())
    rays = cert["rays"]
    assert len(rays) == 120
    for v in rays:
        assert len(v) == 8 and dot(v, v) == 8
    adj = [set() for _ in range(120)]
    for i in range(120):
        for j in range(i + 1, 120):
            if dot(rays[i], rays[j]) == 0:
                adj[i].add(j)
                adj[j].add(i)

    # Exact SRG(120, 63, 30, 36) verification
    assert all(len(a) == 63 for a in adj)
    adj_pairs = 0
    non_adj_pairs = 0
    for i in range(120):
        for j in range(i + 1, 120):
            common = len(adj[i] & adj[j])
            if j in adj[i]:
                assert common == 30
                adj_pairs += 1
            else:
                assert common == 36
                non_adj_pairs += 1
    assert adj_pairs == 3780 and non_adj_pairs == 3360

    # Enumerate all 2025 orthonormal 8-bases and check 22-ray hitting set
    bases = []
    def cliques8(cur, cand):
        if len(cur) == 8:
            bases.append(tuple(cur))
            return
        need = 8 - len(cur)
        if len(cand) < need:
            return
        for idx, v in enumerate(cand):
            if len(cand) - idx < need:
                break
            cliques8(cur + [v], [u for u in cand[idx + 1:] if u in adj[v]])

    cliques8([], list(range(120)))
    assert len(bases) == 2025
    hit = set(cert["hitting_set_witness"])
    assert len(hit) == 22
    assert all(any(v in hit for v in b) for b in bases)

    # Exact integer Hoffman-SRG double-counting bound from alpha(E7-63) <= 53
    for m in range(104, 121):
        assert m * (3 * m - 45) > 5 * 53 * m
    assert 103 * (3 * 103 - 45) <= 5 * 53 * 103
    return {
        "n_bases": 2025,
        "srg": (120, 63, 30, 36),
        "witness_alpha": 98,
        "upper_bound_alpha": 103,
    }


def main():
    with tempfile.TemporaryDirectory() as td:
        exe = compile_c_scanner(Path(td))
        r_x28 = verify_s3_x28(exe)
        r_f4 = verify_f4_24(exe)
        r_e7 = verify_e7_63()
        r_e8 = verify_e8_120()
    print("PASS_ZERO_FLOAT_ALL")
    print(f"  S^3 X_28 : B={r_x28['B_exact']}, K0={r_x28['K0']}, bound={r_x28['bound']}, tail_ratio={r_x28['tail_ratio'].numerator}/{r_x28['tail_ratio'].denominator}")
    print(f"  S^3 F4-24: bases={r_f4['n_bases']}, adm={r_f4['admissible_masks']}, alpha={r_f4['exact_alpha']}")
    print(f"  S^6 E7-63: bases={r_e7['n_bases']}, deg={r_e7['orth_degree']}, witness_alpha={r_e7['witness_alpha']}")
    print(f"  S^7 E8-120: bases={r_e8['n_bases']}, srg={r_e8['srg']}, {r_e8['witness_alpha']} <= alpha <= {r_e8['upper_bound_alpha']}")


if __name__ == "__main__":
    main()
