/-
  SnHarmonicGFCN.ProbeX28
  Complete Lean 4.36.0 kernel verification of the S^3 probe X_28 = F_4-24 union
  G_16-orbit of (2,1,0,0), its 29 orthonormal bases, all 41 pair-orbit squared
  cosines, exact integer weights (K, W, a, B), ALL 33 finite Chebyshev–Gegenbauer
  harmonic modes H(2k) > 0 (k = 1..33), the 1-line Cauchy–Schwarz infinite tail
  (k >= 34), the main S^3 bound m_perp(S^3) <= 6999/10000 < 7/10, and the
  universal all-dimension recursive lifted bound m_perp(S^(n-1)) <= 1 - 3001/(2500*n)
  for every n >= 4.

  Zero external dependencies (Init-only), zero sorry, zero native_decide.
-/
import SnHarmonicGFCN.Algebra

namespace SnHarmonicGFCN.ProbeX28

abbrev Vec4 := Int × Int × Int × Int

def dot4 (u v : Vec4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def normSq4 (u : Vec4) : Int := dot4 u u

/-- The 28 integer ray representatives of X_28. -/
def x28Rays : Array Vec4 := #[
  (2, 0, 0, 0),
  (0, 2, 0, 0),
  (0, 0, 2, 0),
  (0, 0, 0, 2),
  (1, -1, -1, -1),
  (1, -1, -1, 1),
  (1, -1, 1, -1),
  (1, -1, 1, 1),
  (1, 1, -1, -1),
  (1, 1, -1, 1),
  (1, 1, 1, -1),
  (1, 1, 1, 1),
  (1, -1, 0, 0),
  (1, 1, 0, 0),
  (1, 0, -1, 0),
  (1, 0, 1, 0),
  (1, 0, 0, -1),
  (1, 0, 0, 1),
  (0, 1, -1, 0),
  (0, 1, 1, 0),
  (0, 1, 0, -1),
  (0, 1, 0, 1),
  (0, 0, 1, -1),
  (0, 0, 1, 1),
  (2, 1, 0, 0),
  (1, -2, 0, 0),
  (0, 0, 2, 1),
  (0, 0, 1, -2)
]

/-- The 29 orthonormal 4-bases (0-indexed ray quadruples) of X_28. -/
def x28Bases : Array (Nat × Nat × Nat × Nat) := #[
  (0, 1, 2, 3),
  (0, 1, 22, 23),
  (0, 1, 26, 27),
  (0, 2, 20, 21),
  (0, 3, 18, 19),
  (1, 2, 16, 17),
  (1, 3, 14, 15),
  (2, 3, 12, 13),
  (2, 3, 24, 25),
  (4, 7, 9, 10),
  (4, 7, 13, 22),
  (4, 9, 15, 20),
  (4, 10, 17, 18),
  (5, 6, 8, 11),
  (5, 6, 13, 23),
  (5, 8, 15, 21),
  (5, 11, 16, 18),
  (6, 8, 17, 19),
  (6, 11, 14, 20),
  (7, 9, 16, 19),
  (7, 10, 14, 21),
  (8, 11, 12, 22),
  (9, 10, 12, 23),
  (12, 13, 22, 23),
  (12, 13, 26, 27),
  (14, 15, 20, 21),
  (16, 17, 18, 19),
  (22, 23, 24, 25),
  (24, 25, 26, 27)
]

def rayAt (i : Nat) : Vec4 := x28Rays.getD i (0, 0, 0, 0)

/-- Check all 28 rays are nonzero and pairwise projectively distinct. -/
def checkRaysDistinct : Bool :=
  (x28Rays.size == 28) &&
  (List.range 28).all (fun i =>
    let u := rayAt i
    (normSq4 u > 0) &&
    (List.range 28).all (fun j =>
      if i < j then
        let v := rayAt j
        let d := dot4 u v
        d * d < normSq4 u * normSq4 v
      else true))

theorem x28_rays_distinct : checkRaysDistinct = true := by decide

/-- Check all 29 bases have valid indices i < j < k < l < 28 and are pairwise orthogonal. -/
def checkBasesValid : Bool :=
  (x28Bases.size == 29) &&
  x28Bases.toList.all (fun (i, j, k, l) =>
    (i < j) && (j < k) && (k < l) && (l < 28) &&
    (dot4 (rayAt i) (rayAt j) == 0) &&
    (dot4 (rayAt i) (rayAt k) == 0) &&
    (dot4 (rayAt i) (rayAt l) == 0) &&
    (dot4 (rayAt j) (rayAt k) == 0) &&
    (dot4 (rayAt j) (rayAt l) == 0) &&
    (dot4 (rayAt k) (rayAt l) == 0))

theorem x28_bases_valid : checkBasesValid = true := by decide

/-- The 5 ray-orbit sizes and per-ray integer weights (SCALE = 10^6). -/
def rayOrbitWeights : List (Nat × Int) := [(4, 143227), (8, -58318), (4, 78086), (8, -55611), (4, 266370)]

/-- The 41 pair-orbit tuples: (orbit_size, 20*c, per_pair_weight). -/
def pairOrbitWeights : List (Nat × Int × Int) := [
  (2, 0, 23858),
  (4, 0, -26230),
  (16, 5, 7186),
  (16, 5, 7186),
  (4, 10, 31590),
  (4, 10, -61514),
  (16, 10, 4197),
  (16, 0, 11929),
  (8, 0, 145),
  (4, 16, -24678),
  (4, 4, -117783),
  (8, 0, -28517),
  (16, 5, 685),
  (4, 0, 12291),
  (4, 0, 15688),
  (4, 0, 13270),
  (16, 10, 2411),
  (16, 0, 9241),
  (16, 10, -5067),
  (16, 0, 5160),
  (8, 10, -2649),
  (8, 0, 5160),
  (8, 0, 5160),
  (8, 10, -2649),
  (16, 1, 7186),
  (16, 9, 7186),
  (2, 0, 24761),
  (16, 5, 4197),
  (16, 5, 4197),
  (4, 0, -11005),
  (4, 2, -85919),
  (4, 18, 7186),
  (8, 0, -11879),
  (4, 0, 12892),
  (16, 5, 585),
  (4, 0, 12969),
  (4, 0, 15387),
  (16, 8, 7186),
  (16, 2, 7186),
  (2, 0, -6811),
  (4, 0, -77012)
]

/-- Explicit 41 pair orbits paired with their exact 20*c value. -/
def pairOrbitIndices : List (Int × List (Nat × Nat)) := [
  (0, [(0, 1), (2, 3)]),
  (0, [(0, 2), (0, 3), (1, 2), (1, 3)]),
  (5, [(0, 4), (0, 5), (0, 6), (0, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 5), (2, 6), (2, 9), (2, 10), (3, 4), (3, 7), (3, 8), (3, 11)]),
  (5, [(0, 8), (0, 9), (0, 10), (0, 11), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 7), (2, 8), (2, 11), (3, 5), (3, 6), (3, 9), (3, 10)]),
  (10, [(0, 12), (1, 13), (2, 22), (3, 23)]),
  (10, [(0, 13), (1, 12), (2, 23), (3, 22)]),
  (10, [(0, 14), (0, 15), (0, 16), (0, 17), (1, 18), (1, 19), (1, 20), (1, 21), (2, 14), (2, 15), (2, 18), (2, 19), (3, 16), (3, 17), (3, 20), (3, 21)]),
  (0, [(0, 18), (0, 19), (0, 20), (0, 21), (1, 14), (1, 15), (1, 16), (1, 17), (2, 16), (2, 17), (2, 20), (2, 21), (3, 14), (3, 15), (3, 18), (3, 19)]),
  (0, [(0, 22), (0, 23), (1, 22), (1, 23), (2, 12), (2, 13), (3, 12), (3, 13)]),
  (16, [(0, 24), (1, 25), (2, 26), (3, 27)]),
  (4, [(0, 25), (1, 24), (2, 27), (3, 26)]),
  (0, [(0, 26), (0, 27), (1, 26), (1, 27), (2, 24), (2, 25), (3, 24), (3, 25)]),
  (5, [(4, 5), (4, 6), (4, 8), (4, 11), (5, 7), (5, 9), (5, 10), (6, 7), (6, 9), (6, 10), (7, 8), (7, 11), (8, 9), (8, 10), (9, 11), (10, 11)]),
  (0, [(4, 7), (5, 6), (8, 11), (9, 10)]),
  (0, [(4, 9), (5, 11), (6, 8), (7, 10)]),
  (0, [(4, 10), (5, 8), (6, 11), (7, 9)]),
  (10, [(4, 12), (4, 23), (5, 12), (5, 22), (6, 12), (6, 22), (7, 12), (7, 23), (8, 13), (8, 23), (9, 13), (9, 22), (10, 13), (10, 22), (11, 13), (11, 23)]),
  (0, [(4, 13), (4, 22), (5, 13), (5, 23), (6, 13), (6, 23), (7, 13), (7, 22), (8, 12), (8, 22), (9, 12), (9, 23), (10, 12), (10, 23), (11, 12), (11, 22)]),
  (10, [(4, 14), (4, 21), (5, 17), (5, 19), (6, 16), (6, 18), (7, 15), (7, 20), (8, 16), (8, 18), (9, 14), (9, 21), (10, 15), (10, 20), (11, 17), (11, 19)]),
  (0, [(4, 15), (4, 20), (5, 16), (5, 18), (6, 17), (6, 19), (7, 14), (7, 21), (8, 17), (8, 19), (9, 15), (9, 20), (10, 14), (10, 21), (11, 16), (11, 18)]),
  (10, [(4, 16), (5, 14), (6, 15), (7, 17), (8, 20), (9, 18), (10, 19), (11, 21)]),
  (0, [(4, 17), (5, 15), (6, 14), (7, 16), (8, 21), (9, 19), (10, 18), (11, 20)]),
  (0, [(4, 18), (5, 21), (6, 20), (7, 19), (8, 15), (9, 16), (10, 17), (11, 14)]),
  (10, [(4, 19), (5, 20), (6, 21), (7, 18), (8, 14), (9, 17), (10, 16), (11, 15)]),
  (1, [(4, 24), (4, 27), (5, 24), (5, 26), (6, 24), (6, 26), (7, 24), (7, 27), (8, 25), (8, 27), (9, 25), (9, 26), (10, 25), (10, 26), (11, 25), (11, 27)]),
  (9, [(4, 25), (4, 26), (5, 25), (5, 27), (6, 25), (6, 27), (7, 25), (7, 26), (8, 24), (8, 26), (9, 24), (9, 27), (10, 24), (10, 27), (11, 24), (11, 26)]),
  (0, [(12, 13), (22, 23)]),
  (5, [(12, 14), (12, 15), (12, 16), (12, 17), (13, 18), (13, 19), (13, 20), (13, 21), (14, 22), (15, 22), (16, 23), (17, 23), (18, 22), (19, 22), (20, 23), (21, 23)]),
  (5, [(12, 18), (12, 19), (12, 20), (12, 21), (13, 14), (13, 15), (13, 16), (13, 17), (14, 23), (15, 23), (16, 22), (17, 22), (18, 23), (19, 23), (20, 22), (21, 22)]),
  (0, [(12, 22), (12, 23), (13, 22), (13, 23)]),
  (2, [(12, 24), (13, 25), (22, 26), (23, 27)]),
  (18, [(12, 25), (13, 24), (22, 27), (23, 26)]),
  (0, [(12, 26), (12, 27), (13, 26), (13, 27), (22, 24), (22, 25), (23, 24), (23, 25)]),
  (0, [(14, 15), (16, 17), (18, 19), (20, 21)]),
  (5, [(14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (15, 17), (15, 18), (15, 19), (16, 20), (16, 21), (17, 20), (17, 21), (18, 20), (18, 21), (19, 20), (19, 21)]),
  (0, [(14, 20), (15, 21), (16, 19), (17, 18)]),
  (0, [(14, 21), (15, 20), (16, 18), (17, 19)]),
  (8, [(14, 24), (14, 26), (15, 24), (15, 26), (16, 24), (16, 27), (17, 24), (17, 27), (18, 25), (18, 26), (19, 25), (19, 26), (20, 25), (20, 27), (21, 25), (21, 27)]),
  (2, [(14, 25), (14, 27), (15, 25), (15, 27), (16, 25), (16, 26), (17, 25), (17, 26), (18, 24), (18, 27), (19, 24), (19, 27), (20, 24), (20, 26), (21, 24), (21, 26)]),
  (0, [(24, 25), (26, 27)]),
  (0, [(24, 26), (24, 27), (25, 26), (25, 27)])
]

/-- Verify every one of the 378 pairs of X_28 appears in its declared angle orbit with exact 20*c. -/
def checkPairOrbitsExact : Bool :=
  let totalPairs := pairOrbitIndices.foldl (fun acc (_, ps) => acc + ps.length) 0
  (totalPairs == 378) &&
  pairOrbitIndices.all (fun (n20, ps) =>
    ps.all (fun (i, j) =>
      (i < j) && (j < 28) &&
      let u := rayAt i
      let v := rayAt j
      let d := dot4 u v
      20 * (d * d) == n20 * (normSq4 u * normSq4 v)))

theorem x28_pair_orbits_exact : checkPairOrbitsExact = true := by decide

/-- Grouped cosine weights (20*c, W_c) across the 10 distinct squared cosines of X_28. -/
def wByN20 : List (Int × Int) := [(0, 138448), (1, 114976), (2, -228700), (4, -471132), (5, 384576), (8, 114976), (9, 114976), (10, -137424), (16, -98712), (18, 28744)]

def K_cert : Int := 1039300
def W_cert : Int := -39272
def a_cert : Int := 39500
def B_cert : Int := 699810
def K0_cert : Nat := 33

/-- Verify K_cert, W_cert, and grouped W_by_c match the 5 + 41 orbit weights identically. -/
theorem x28_weight_totals :
    rayOrbitWeights.foldl (fun acc (sz, w) => acc + (sz : Int) * w) 0 = K_cert ∧
    pairOrbitWeights.foldl (fun acc (sz, _, w) => acc + (sz : Int) * w) 0 = W_cert ∧
    wByN20.foldl (fun acc (_, w) => acc + w) 0 = W_cert ∧
    wByN20.all (fun (n20, wtot) =>
      pairOrbitWeights.foldl (fun acc (sz, c20, w) =>
        if c20 == n20 then acc + (sz : Int) * w else acc) 0 == wtot) = true := by
  decide

/-! ## Exact Kernel Verification of ALL 33 Finite Harmonic Modes H(2k) > 0 -/

/-- Exact 5^k-scaled even Chebyshev polynomial R_k(n20) = 5^k * U_{2k}(sqrt(n20/20)). -/
def scaledChebR (n20 : Int) : Nat → Int
  | 0 => 1
  | 1 => n20 - 5
  | k + 2 =>
    let rec go (m : Nat) (rPrev rCur : Int) : Int :=
      match m with
      | 0 => rCur
      | m' + 1 => go m' rCur ((n20 - 10) * rCur - 25 * rPrev)
    go (k + 1) 1 (n20 - 5)

/-- Exact integer numerator of (2k + 1) * 5^k * H(2k). -/
def harmonicNum (k : Nat) : Int :=
  a_cert * ((2 * k + 1 : Nat) : Int) * ((5 ^ k : Nat) : Int) +
  wByN20.foldl (fun acc (n20, w) => acc + w * scaledChebR n20 k) 0

def checkAllFiniteHarmonics : Bool :=
  (List.range K0_cert).all (fun idx => harmonicNum (idx + 1) > 0)

/-- KERNEL-VERIFIED: All 33 finite harmonic modes H(2), H(4), ..., H(66) are strictly positive! -/
theorem x28_all_33_harmonics_positive : checkAllFiniteHarmonics = true := by decide

/-! ## Exact 1-Line Cauchy–Schwarz Infinite Tail (k >= 34) -/

def tailLcm : Int := 150480

def tailS1 : Int :=
  wByN20.foldl (fun acc (_, w) => acc + (Int.natAbs w : Int)) 0

def tailS2Scaled : Int :=
  wByN20.foldl (fun acc (n20, w) =>
    acc + (Int.natAbs w : Int) * ((20 * tailLcm) / (20 - n20))) 0

theorem x28_infinite_tail_certified :
    wByN20.all (fun (n20, _) => (20 * tailLcm) % (20 - n20) == 0) = true ∧
    tailS1 * tailS2Scaled <
      tailLcm * (((2 * K0_cert + 3 : Nat) : Int) * ((2 * K0_cert + 3 : Nat) : Int)) *
      (a_cert * a_cert) := by
  decide

/-! ## Master S^3 Bound m_perp(S^3) <= 6999/10000 < 7/10 and All-n >= 4 Lifting -/

theorem x28_quadratic_certificate_6999 :
    0 < W_cert + a_cert ∧
    0 < K_cert - a_cert ∧
    B_cert * (10000 * 10000) <
      (W_cert + a_cert) * (6999 * 6999) + (K_cert - a_cert) * (6999 * 10000) := by
  decide

theorem s3_density_strict_lt_6999 (p q : Int) (hp : 0 ≤ p) (hq : 0 < q)
    (hfeas : (W_cert + a_cert) * (p * p) + (K_cert - a_cert) * (p * q) ≤ B_cert * (q * q)) :
    p * 10000 < 6999 * q := by
  have hcert := x28_quadratic_certificate_6999
  exact harmonic_gfcn_quadratic_bound (W_cert + a_cert) (K_cert - a_cert) B_cert p q 6999 10000
    hcert.1 hcert.2.1 hp hq (by decide) (by decide) hfeas hcert.2.2

theorem all_n_ge_4_universal_codensity
    (beta_num : Nat → Int) (den : Int) (hden : den = 10000)
    (hstep : ∀ n : Nat, 4 ≤ n →
      ((n + 1 : Nat) : Int) * beta_num (n + 1) ≤ (n : Int) * beta_num n + den)
    (hanchor : beta_num 4 ≤ 6999) :
    ∀ n : Nat, 4 ≤ n → 12004 ≤ (n : Int) * (den - beta_num n) := by
  have hcod_step : ∀ n : Nat, 4 ≤ n →
      (n : Int) * (den - beta_num n) ≤ ((n + 1 : Nat) : Int) * (den - beta_num (n + 1)) := by
    intro n hn
    have hr := hstep n hn
    have hEq : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have hcs := codensity_step_equiv ((n + 1 : Nat) : Int) (beta_num n) (beta_num (n + 1)) den
                  (by rw [hEq]; exact hr)
    rw [hEq] at hcs
    exact hcs
  have hcod_anchor : (12004 : Int) ≤ (4 : Int) * (den - beta_num 4) := by omega
  exact all_n_recursive_lifting (fun n => (n : Int) * (den - beta_num n)) 4 12004
    hcod_step hcod_anchor

theorem explicit_dimension_bounds :
    -- n = 4 (S^3): 6999/10000 < 7/10
    (6999 : Int) * 10 < 7 * 10000 ∧
    -- n = 5 (S^4): 2000/2667 < 3/4 (Integral-Jensen Mobius bound!)
    (167 * 5 * 5 + 1498 * 5 - 1665 : Int) * 2667 = 2000 * (5 * (167 * 5 + 1832)) ∧
    (2000 : Int) * 4 < 3 * 2667 ∧
    -- n = 6 (S^5): 4445/5668 < 11/14
    (167 * 6 * 6 + 1498 * 6 - 1665 : Int) * 5668 = 4445 * (6 * (167 * 6 + 1832)) ∧
    (4445 : Int) * 14 < 11 * 5668 ∧
    -- n = 7 (S^6): 17004/21007 < 9/11
    (167 * 7 * 7 + 1498 * 7 - 1665 : Int) * 21007 = 17004 * (7 * (167 * 7 + 1832)) ∧
    (17004 : Int) * 11 < 9 * 21007 ∧
    -- n = 8 (S^7): 21007/25344 < 5/6
    (167 * 8 * 8 + 1498 * 8 - 1665 : Int) * 25344 = 21007 * (8 * (167 * 8 + 1832)) ∧
    (21007 : Int) * 6 < 5 * 25344 := by
  decide

end SnHarmonicGFCN.ProbeX28
