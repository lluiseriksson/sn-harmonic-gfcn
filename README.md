# Chebyshev–Gegenbauer Harmonic Duality & Integral–Jensen Slice Lifting for $m_\perp(S^{n-1})$ ($n \ge 4$)

[![CI](https://github.com/lluiseriksson/sn-harmonic-gfcn/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/sn-harmonic-gfcn/actions/workflows/ci.yml)
[![AIRR.SCIENCE](https://img.shields.io/badge/AIRR.SCIENCE-ARR--2026--3G2JGYCTVE9TCAHF-blue)](https://airr.science/papers/ARR-2026-3G2JGYCTVE9TCAHF/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(35%20theorems)-brightgreen)](lean/AuditAxioms.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Sovereign Publication:** [https://airr.science/papers/ARR-2026-3G2JGYCTVE9TCAHF/](https://airr.science/papers/ARR-2026-3G2JGYCTVE9TCAHF/)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Main Results

Let $m_\perp(S^{n-1})$ be the supremum normalized surface measure of measurable subsets $A \subset S^{n-1}$ containing no orthonormal basis of $\mathbb{R}^n$. While Castro-Silva et al.'s (2022) recursive Lovász theta framework collapses to the trivial bound $(n-1)/n$ for orthonormal bases and Zakharov's (2025) uniform bound is ineffective, this repository certifies explicit, formally verified upper bounds strictly improving $(n-1)/n$ in **every dimension $n \ge 4$**:

1. **$S^3$ World Record (`< 7/10`):** On the $G_{16}$-symmetric 28-ray integer probe $X_{28} = F_4 \cup \{(2,1,0,0), (1,-2,0,0), (0,0,2,1), (0,0,1,-2)\}$ (29 orthonormal bases, $77{,}305{,}071$ raw admissible masks), Chebyshev–Gegenbauer $U_{2k}(t)/(2k+1)$ Harmonic GFCN Duality proves unconditionally
   $$m_\perp(S^3) \le \frac{6999}{10000} = 0.6999 < \frac{7}{10},$$
   closing **35.5%** of the gap between the equatorial belt $\{|x_1| < 1/2\}$ ($\frac{1}{3} + \frac{\sqrt{3}}{2\pi} \approx 0.608998$) and $3/4$, and strictly beating the $F_4$-24 ceiling $17/24 = 0.708333$. Because $S^3$ harmonics decay as $O(1/k)$, $K_0 = 33$ only, allowing **all 33 finite harmonic modes $H(2k) > 0$** and the infinite tail to be kernel-verified directly inside Lean 4.36.0.
2. **Exact Integral–Jensen Slice-Lifting Law & Möbius Closure (all $n \ge 4$):** For every $n \ge 3$,
   $$m_\perp(S^{n-1}) \le \frac{(n-2)(n-1)}{n\bigl(2(n-2) - (n-1)\,m_\perp(S^{n-2})\bigr)},$$
   strictly dominating Cauchy–Schwarz lifting and solving in exact closed form via the Möbius linearization $v_n = (n-1)/(n(1-\beta_n) - 1) = v_4 + (n-4)$. Anchored at $m_\perp(S^3) \le 6999/10000$:
   $$m_\perp(S^{n-1}) \le 1 - \frac{334\,n + 1665}{n(167\,n + 1832)} = 1 - \frac{2}{n} + O\!\left(\frac{1}{n^2}\right) \qquad (\forall\, n \ge 4),$$
   yielding $m_\perp(S^4) \le \frac{2000}{2667} \approx 0.749906 < \frac{3}{4}$, $m_\perp(S^5) \le \frac{4445}{5668} \approx 0.784227$, $m_\perp(S^6) \le \frac{17004}{21007} \approx 0.809444$, and $m_\perp(S^7) \le \frac{21007}{25344} \approx 0.828875$, asymptotically doubling the trivial codensity $1/n \to 2/n$.
3. **Direct Exceptional Root-System Probes:** $F_4$-24 ($\alpha = 17 \implies 17/24$ on $S^3$), $E_7$-63 ($\alpha = 53 \implies 53/63$ on $S^6$), and $E_8$-120 ($98 \le \alpha \le 103 \implies 103/120$ on $S^7$ via a 3-line Hoffman–$\operatorname{srg}(120,63,30,36)$ double-counting proof).

## Repository Structure

- `certificates/` — Exact integer/rational JSON certificates (`s3_x28_exact_cert.json`, `s3_f4_24_cert.json`, `s6_e7_63_cert.json`, `s7_e8_120_cert.json`).
- `scripts/verify_raw_masks_s3.c` — Standalone zero-symmetry-trust 64-bit integer exhaustive C scanner over all $2^{28}$ raw subsets of $X_{28}$ ($77{,}305{,}071$ admissible masks, $B = 699{,}810$) and all $2^{24}$ subsets of $F_4$-24.
- `scripts/verify_zero_float.py` — AST-audited zero-float stdlib Python verifier for all certificates, Chebyshev–Gegenbauer modes, infinite tail, Möbius sequence, and $\operatorname{srg}(120,63,30,36)$.
- `tests/test_certificates.py` — Pytest suite including strict AST zero-float enforcement.
- `lean/SnHarmonicGFCN/` — Standalone Init-only Lean 4.36.0 formalization (`Algebra.lean`, `ProbeX28.lean`, `RootSystems.lean`, `AuditAxioms.lean`; 35 audited theorems, `-DwarningAsError=true`, 0 `sorry`, 0 `native_decide`).
- `paper/main.tex` — Complete A4 LaTeX manuscript (including full 46-term dual certificate in Appendix A).

## Reproduce All Checks Locally

```bash
# 1. Layer-1 AST zero-float Python + 64-bit C raw mask verification
pytest -v tests/test_certificates.py
python3 scripts/verify_zero_float.py

# 2. Layer-2 Lean 4.36.0 kernel verification & axiom audit (35 theorems)
cd lean
lake build
lake env lean AuditAxioms.lean
```
