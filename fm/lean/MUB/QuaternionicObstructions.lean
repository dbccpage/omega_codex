import Std

/-!
Core-only Lean 4.33.0 formalization of Noah Erlwein's quaternionic MUB(6) obstruction
combinatorics, exact Cayley/stereographic curve perturbation bounds on `v = iu`,
Lemma `lem:quat-physical-trace`, and concrete 4-component Target B2 closed-interval
certificates synchronized verbatim with `omega_mub_math::quaternionic_obstructions`.

Core Lean 4.33.0 only (no Mathlib, complete proofs, kernel-checked decisions,
no custom declarations).
The frozen deposit `fm/lean/MUB/QuaternionicMUB6.lean` remains untouched.

AuthorityEffect: None.
-/
namespace MUB.QuaternionicObstructions

-- ============================================================================
-- Section 1: Combinatorial & Partition Identities (`regular`, `pairs`, `circles`)
-- ============================================================================

def choose2 (n : Nat) : Nat := n * (n - 1) / 2
def choose2Rep (n : Nat) : Nat := n * (n + 1) / 2
def choose3Rep (n : Nat) : Nat := n * (n + 1) * (n + 2) / 6

theorem pairs_unordered_count : choose2 384 = 73536 := by decide

theorem pairs_candidate_partition :
    624 + 192 = 816 ∧ 528 + 96 = 624 ∧ 168 + 24 = 192 ∧ 816 ≤ 73536 := by decide

theorem pluecker_monomial_dimensions :
    choose2 8 = 28 ∧
    (8 * 7 * 6 * 5) / 24 = 70 ∧
    choose2Rep 8 = 36 ∧
    choose2Rep 9 = 45 ∧
    choose2Rep 11 = 66 ∧
    choose3Rep 11 = 286 ∧
    choose2Rep 12 = 78 ∧
    choose3Rep 12 = 364 := by decide

theorem regular_circle_label_collapse :
    4 * 4 * 2 = 32 ∧ 2 * 2 * 2 = 8 ∧ 8 * 4 = 32 ∧ 32 * 5 * (6 + 18) = 3840 := by decide

theorem regular_zero_coord_multiplicity :
    48 * 8 = 384 ∧ 384 * 8 * 192 = 589824 := by decide

structure CircleId where
  m : Fin 2
  l : Fin 2
  s : Bool
  deriving DecidableEq, Repr

def allCircles : List CircleId :=
  ([0, 1] : List (Fin 2)).flatMap fun m =>
    ([0, 1] : List (Fin 2)).flatMap fun l =>
      ([false, true] : List Bool).map fun s => ⟨m, l, s⟩

/-- Exact orthogonality relation on the 8 distinct circles: `K_{2,2} ⊔ K_{2,2}`. -/
def circleOrth (a b : CircleId) : Bool :=
  (a.m != b.m) && (a.l == b.l)

theorem circle_count_eq_eight : allCircles.length = 8 := by decide

theorem circle_orth_irrefl_symm :
    allCircles.all (fun a => !circleOrth a a) = true ∧
    allCircles.all (fun a => allCircles.all (fun b => circleOrth a b == circleOrth b a)) = true := by
  decide

theorem circle_orth_regular_degree_two :
    allCircles.all (fun a => (allCircles.filter (fun b => circleOrth a b)).length == 2) = true := by
  decide

/-- Exhaustive triangle-freeness of the 8-circle orthogonality graph (clique number <= 2). -/
theorem circle_orth_triangle_free (a b c : CircleId) :
    ¬ (circleOrth a b = true ∧ circleOrth b c = true ∧ circleOrth a c = true) := by
  rcases a with ⟨am, al, as⟩
  rcases b with ⟨bm, bl, bs⟩
  rcases c with ⟨cm, cl, cs⟩
  revert am al as bm bl bs cm cl cs
  decide

/-- Attainment of clique size 2 on the 8 circles. -/
theorem circle_orth_clique_two_witness :
    circleOrth ⟨0, 0, true⟩ ⟨1, 0, true⟩ = true := by decide

/-- Exact `MIXED_PROOF.md` separation inequality: `3/40 - 1/48 - 3*10^-9 > 1/20`. -/
theorem mixed_circle_box_separation :
    (1 / 20 : Rat) < (3 / 40 : Rat) - 1 / 48 - 3 / 1000000000 := by grind

/-- Exact mod-241 cyclotomic root witnesses used by `verify_circle_pluecker.py`. -/
theorem circles_mod241_roots :
    241 % 24 = 1 ∧
    (2 ^ 24) % 241 = 1 ∧
    (2 ^ 12) % 241 = 240 ∧
    (2 ^ 8) % 241 = 15 ∧ 15 ≠ 1 ∧
    (2 ^ 6 * 2 ^ 6) % 241 = 240 ∧
    (2 * 121) % 241 = 1 ∧
    (((2 ^ 3 + 2 ^ 21) * 121) % 241) ^ 2 % 241 = 121 := by decide

-- ============================================================================
-- Section 2: Exact Cayley / Stereographic Unit-Circle & Closed-Interval Chords
-- ============================================================================

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hp : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hn hn
    grind

private theorem rat_div_mul_cancel (a b : Rat) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem rat_eq_of_mul_right (x y b : Rat) (hb : b ≠ 0) (h : x * b = y * b) : x = y := by
  have h1 : x * b * b⁻¹ = y * b * b⁻¹ := congrArg (· * b⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.mul_one] at h1
  exact h1

private theorem rat_inv_nonneg_of_pos (b : Rat) (hb : 0 < b) : 0 ≤ b⁻¹ := by
  by_cases h : 0 ≤ b⁻¹
  · exact h
  · have hne : b ≠ 0 := by grind
    have hneg : 0 ≤ -b⁻¹ := by grind
    have hmul : 0 ≤ b * (-b⁻¹) := Rat.mul_nonneg (by grind) hneg
    have hinv : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hne
    grind

private theorem rat_div_le_of_mul_le (a b c : Rat) (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hne : b ≠ 0 := by grind
  have hinv_nn : 0 ≤ b⁻¹ := rat_inv_nonneg_of_pos b hb
  have hdiff : 0 ≤ c * b - a := by grind
  have hprod : 0 ≤ (c * b - a) * b⁻¹ := Rat.mul_nonneg hdiff hinv_nn
  have hcancel : c * b * b⁻¹ = c := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hne, Rat.mul_one]
  rw [Rat.div_def]
  grind

def cayleyDen (t : Rat) : Rat := 1 + t * t
def cayleyRe (t : Rat) : Rat := (1 - t * t) / cayleyDen t
def cayleyIm (t : Rat) : Rat := (2 * t) / cayleyDen t

theorem cayley_den_ge_one (t : Rat) : 1 ≤ cayleyDen t := by
  have h := rat_sq_nonneg t
  simp only [cayleyDen]
  grind

theorem cayley_den_pos (t : Rat) : 0 < cayleyDen t := by
  have h := cayley_den_ge_one t
  grind

theorem cayley_den_ne_zero (t : Rat) : cayleyDen t ≠ 0 := by
  have h := cayley_den_pos t
  grind

/-- Exact unit circle identity: `|c(t)|^2 = 1` for ALL `t : Rat`. -/
theorem cayley_norm_sq_eq_one (t : Rat) :
    cayleyRe t * cayleyRe t + cayleyIm t * cayleyIm t = 1 := by
  let d := cayleyDen t
  have hd : d ≠ 0 := cayley_den_ne_zero t
  have hd2 : d * d ≠ 0 := by
    have hge := cayley_den_ge_one t
    have hm := Rat.mul_nonneg (a := d - 1) (b := d) (by grind) (by grind)
    grind
  have hr : cayleyRe t * d = 1 - t * t := rat_div_mul_cancel (1 - t * t) d hd
  have hi : cayleyIm t * d = 2 * t := rat_div_mul_cancel (2 * t) d hd
  apply rat_eq_of_mul_right _ _ (d * d) hd2
  have hmul :
      (cayleyRe t * cayleyRe t + cayleyIm t * cayleyIm t) * (d * d) =
        (cayleyRe t * d) * (cayleyRe t * d) + (cayleyIm t * d) * (cayleyIm t * d) := by
    grind
  rw [hmul, hr, hi]
  have hd_def : d = 1 + t * t := rfl
  rw [hd_def]
  grind

/-- Exact `v(t) = i * u(t)` unit circle identity: `|-Im(c(t))|^2 + |Re(c(t))|^2 = 1`. -/
theorem cayley_v_eq_iu_norm_sq_eq_one (t : Rat) :
    (-cayleyIm t) * (-cayleyIm t) + cayleyRe t * cayleyRe t = 1 := by
  have h := cayley_norm_sq_eq_one t
  grind

/-- Exact chord identity around `u_0 = 1`: `|c(t) - 1|^2 = 4 t^2 / (1 + t^2)`. -/
theorem cayley_chord_sq_eq (t : Rat) :
    (cayleyRe t - 1) * (cayleyRe t - 1) + cayleyIm t * cayleyIm t =
      (4 * t * t) / cayleyDen t := by
  let d := cayleyDen t
  have hd : d ≠ 0 := cayley_den_ne_zero t
  have hd2 : d * d ≠ 0 := by
    have hge := cayley_den_ge_one t
    have hm := Rat.mul_nonneg (a := d - 1) (b := d) (by grind) (by grind)
    grind
  have hr : cayleyRe t * d = 1 - t * t := rat_div_mul_cancel (1 - t * t) d hd
  have hi : cayleyIm t * d = 2 * t := rat_div_mul_cancel (2 * t) d hd
  have hrhs : ((4 * t * t) / d) * d = 4 * t * t := rat_div_mul_cancel (4 * t * t) d hd
  apply rat_eq_of_mul_right _ _ (d * d) hd2
  have hl :
      ((cayleyRe t - 1) * (cayleyRe t - 1) + cayleyIm t * cayleyIm t) * (d * d) =
        (cayleyRe t * d - d) * (cayleyRe t * d - d) + (cayleyIm t * d) * (cayleyIm t * d) := by
    grind
  have hrr : ((4 * t * t) / d) * (d * d) = (((4 * t * t) / d) * d) * d := by grind
  rw [hl, hrr, hr, hi, hrhs]
  have hd_def : d = 1 + t * t := rfl
  rw [hd_def]
  grind

/-- Exact general chord identity between ANY two stereographic points `t, t0 : Rat`. -/
theorem cayley_general_chord_sq_eq (t t0 : Rat) :
    (cayleyRe t - cayleyRe t0) * (cayleyRe t - cayleyRe t0) +
    (cayleyIm t - cayleyIm t0) * (cayleyIm t - cayleyIm t0) =
      (4 * (t - t0) * (t - t0)) / (cayleyDen t * cayleyDen t0) := by
  let d := cayleyDen t
  let d0 := cayleyDen t0
  have hd : d ≠ 0 := cayley_den_ne_zero t
  have hd0 : d0 ≠ 0 := cayley_den_ne_zero t0
  have hge_d : 1 ≤ d := cayley_den_ge_one t
  have hge_d0 : 1 ≤ d0 := cayley_den_ge_one t0
  have hdd0_ge : 1 ≤ d * d0 := by
    have hm := Rat.mul_nonneg (a := d - 1) (b := d0) (by grind) (by grind)
    grind
  have hdd0 : d * d0 ≠ 0 := by grind
  have hdd0_sq : (d * d0) * (d * d0) ≠ 0 := by
    have hm := Rat.mul_nonneg (a := d * d0 - 1) (b := d * d0) (by grind) (by grind)
    grind
  have hr : cayleyRe t * d = 1 - t * t := rat_div_mul_cancel (1 - t * t) d hd
  have hi : cayleyIm t * d = 2 * t := rat_div_mul_cancel (2 * t) d hd
  have hr0 : cayleyRe t0 * d0 = 1 - t0 * t0 := rat_div_mul_cancel (1 - t0 * t0) d0 hd0
  have hi0 : cayleyIm t0 * d0 = 2 * t0 := rat_div_mul_cancel (2 * t0) d0 hd0
  have hrhs :
      ((4 * (t - t0) * (t - t0)) / (d * d0)) * (d * d0) = 4 * (t - t0) * (t - t0) :=
    rat_div_mul_cancel (4 * (t - t0) * (t - t0)) (d * d0) hdd0
  apply rat_eq_of_mul_right _ _ ((d * d0) * (d * d0)) hdd0_sq
  have hl :
      ((cayleyRe t - cayleyRe t0) * (cayleyRe t - cayleyRe t0) +
        (cayleyIm t - cayleyIm t0) * (cayleyIm t - cayleyIm t0)) * ((d * d0) * (d * d0)) =
        ((cayleyRe t * d) * d0 - (cayleyRe t0 * d0) * d) *
          ((cayleyRe t * d) * d0 - (cayleyRe t0 * d0) * d) +
        ((cayleyIm t * d) * d0 - (cayleyIm t0 * d0) * d) *
          ((cayleyIm t * d) * d0 - (cayleyIm t0 * d0) * d) := by
    grind
  have hrr :
      ((4 * (t - t0) * (t - t0)) / (d * d0)) * ((d * d0) * (d * d0)) =
        (((4 * (t - t0) * (t - t0)) / (d * d0)) * (d * d0)) * (d * d0) := by
    grind
  rw [hl, hrr, hr, hi, hr0, hi0, hrhs]
  have hd_def : d = 1 + t * t := rfl
  have hd0_def : d0 = 1 + t0 * t0 := rfl
  rw [hd_def, hd0_def]
  grind

/-- Universal chord upper bound around `u_0 = 1`: `|c(t) - 1|^2 ≤ 4 t^2`. -/
theorem cayley_chord_sq_le_four_sq (t : Rat) :
    (cayleyRe t - 1) * (cayleyRe t - 1) + cayleyIm t * cayleyIm t ≤ 4 * t * t := by
  rw [cayley_chord_sq_eq t]
  apply rat_div_le_of_mul_le _ _ _ (cayley_den_pos t)
  have hsq : 0 ≤ t * t := rat_sq_nonneg t
  have hge : 1 ≤ cayleyDen t := cayley_den_ge_one t
  have hm := Rat.mul_nonneg (a := 4 * t * t) (b := cayleyDen t - 1) (by grind) (by grind)
  grind

/-- Universal general chord upper bound: `|c(t) - c(t0)|^2 ≤ 4 (t - t0)^2`. -/
theorem cayley_general_chord_sq_le_four_sq (t t0 : Rat) :
    (cayleyRe t - cayleyRe t0) * (cayleyRe t - cayleyRe t0) +
    (cayleyIm t - cayleyIm t0) * (cayleyIm t - cayleyIm t0) ≤
      4 * (t - t0) * (t - t0) := by
  rw [cayley_general_chord_sq_eq t t0]
  have hd_ge : 1 ≤ cayleyDen t := cayley_den_ge_one t
  have hd0_ge : 1 ≤ cayleyDen t0 := cayley_den_ge_one t0
  have hdd0_ge : 1 ≤ cayleyDen t * cayleyDen t0 := by
    have hm := Rat.mul_nonneg (a := cayleyDen t - 1) (b := cayleyDen t0) (by grind) (by grind)
    grind
  apply rat_div_le_of_mul_le _ _ _ (by grind)
  have hsq : 0 ≤ (t - t0) * (t - t0) := rat_sq_nonneg (t - t0)
  have hm := Rat.mul_nonneg
    (a := 4 * (t - t0) * (t - t0))
    (b := cayleyDen t * cayleyDen t0 - 1)
    (by grind) (by grind)
  grind

/-- Closed rational interval chord theorem on `[-eps, +eps]` (`eps > 0`, length `2*eps > 0`,
BOTH endpoints `t = -eps` and `t = +eps` included). -/
theorem cayley_chord_sq_bound_on_closed_interval
    (eps t : Rat) (heps : 0 < eps) (hlo : -eps ≤ t) (hhi : t ≤ eps) :
    (cayleyRe t - 1) * (cayleyRe t - 1) + cayleyIm t * cayleyIm t ≤ 4 * eps * eps ∧
    0 < 2 * eps := by
  have hchord := cayley_chord_sq_le_four_sq t
  have hsq : t * t ≤ eps * eps := by
    have hm := Rat.mul_nonneg (a := eps - t) (b := eps + t) (by grind) (by grind)
    grind
  grind

/-- Explicit endpoint inclusion theorem for `[-eps, +eps]` (`eps > 0`). -/
theorem cayley_both_endpoints_included (eps : Rat) (heps : 0 < eps) :
    (-eps ≤ -eps ∧ -eps ≤ eps) ∧
    (-eps ≤ eps ∧ eps ≤ eps) ∧
    (cayleyRe (-eps) - 1) * (cayleyRe (-eps) - 1) + cayleyIm (-eps) * cayleyIm (-eps) ≤
      4 * eps * eps ∧
    (cayleyRe eps - 1) * (cayleyRe eps - 1) + cayleyIm eps * cayleyIm eps ≤
      4 * eps * eps ∧
    0 < 2 * eps := by
  have hL := cayley_chord_sq_bound_on_closed_interval eps (-eps) heps (by grind) (by grind)
  have hR := cayley_chord_sq_bound_on_closed_interval eps eps heps (by grind) (by grind)
  grind

-- ============================================================================
-- Section 3: Exact Bra Lipschitz, H_20 Spectral Norm, Constants & ||z||_2 < 2
-- ============================================================================

/-- Squared Euclidean chord length `|c(t) - 1|^2` on the unit circle. -/
def cayleyChordSq (t : Rat) : Rat :=
  (cayleyRe t - 1) * (cayleyRe t - 1) + cayleyIm t * cayleyIm t

/-- Squared operator norm `4 |u - u_0|^2` of `Delta A = A'(u) - A'(u_0)`. -/
def braDeltaOpSq (duSq : Rat) : Rat :=
  4 * duSq

/-- Scalar row/total squared-norm aggregation step for `Delta A = A'(u) - A'(u_0)`:
each row has squared norm `4 |u - u_0|^2`, total Frobenius squared `16 |u - u_0|^2`.
(Lean formalizes the scalar aggregation step; the full `4×12` matrix Gram identities over
`Z[zeta_24]` are symbolically certified in `circles.rs::verify_exact_gram_identities`.) -/
theorem bra_delta_frob_sq_exact (duSq : Rat) :
    (0 : Rat) + (1 / 2 + 1 / 2 + 1 / 2 + 1 / 2) * duSq +
      (1 / 2 + 1 / 2 + 1 / 2 + 1 / 2) * duSq = 4 * duSq ∧
    4 * (4 * duSq) = 16 * duSq := by grind

/-- Scalar `r = 1` vs `r = 2` cross-term cancellation step `s * duSq + (-s) * duSq = 0`.
(Lean formalizes the scalar cancellation step; the full `4×12` matrix identities
`A_p A_q^* = 0` (`p ≠ q`) and `A_1 A_1^* + A_2 A_2^* = 4 I_4` over `Z[zeta_24]` across all
4 components `(l, s)` are symbolically certified in `circles.rs::verify_exact_gram_identities`.) -/
theorem bra_delta_cross_term_cancellation (s duSq : Rat) :
    s * duSq + (-s) * duSq = 0 := by grind

/-- Combined closed-interval bra operator-norm bound:
`||Delta A||_2^2 = 4 |u - u_0|^2 ≤ 16 eps^2 = (4 eps)^2`. -/
theorem bra_delta_op_sq_on_closed_interval
    (eps t : Rat) (heps : 0 < eps) (hlo : -eps ≤ t) (hhi : t ≤ eps) :
    braDeltaOpSq (cayleyChordSq t) ≤ (4 * eps) * (4 * eps) := by
  have h := (cayley_chord_sq_bound_on_closed_interval eps t heps hlo hhi).1
  simp only [braDeltaOpSq, cayleyChordSq]
  grind

/-- Exact 5-variable rational quadratic-form bound `x^T (36 I_5 - 6 J_5) x ≤ 36 ||x||^2`.
(Lean formalizes the 5-variable block quadratic-form step; the full `20×66` matrix identity
`H_20 H_20^* = direct_sum_{b=0}^3 (36 I_5 - 6 J_5)` over `Z[zeta_24]` is symbolically
certified in `circles.rs::verify_exact_gram_identities`.) -/
theorem h20_block_spectral_bound (x0 x1 x2 x3 x4 : Rat) :
    36 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) -
      6 * ((x0 + x1 + x2 + x3 + x4) * (x0 + x1 + x2 + x3 + x4)) ≤
    36 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) := by
  have h := rat_sq_nonneg (x0 + x1 + x2 + x3 + x4)
  grind

/-- Exact rational constant comparisons used in the Target B2 perturbation chain:
`||tau||_2 = sqrt(6) < 3`, `C_Q = 2*sqrt(3) < 7/2`, measurement truncation `sqrt(1500) < 39`,
single nearest rounding `sqrt(280) < 17`, `sqrt(6) < 3`, and `sqrt(2730) < 53`. -/
theorem exact_spectral_and_rounding_constants :
    (6 : Rat) < 3 * 3 ∧
    (12 : Rat) < (7 / 2 : Rat) * (7 / 2) ∧
    (1500 : Rat) < 39 * 39 ∧
    (280 : Rat) < 17 * 17 ∧
    (2730 : Rat) < 53 * 53 := by grind

/-- Gram defect `< 1/100` implies `sqrt(1 - g) > 99/100`. -/
theorem gram_defect_sqrt_lower :
    (99 / 100 : Rat) * (99 / 100) < 1 - 1 / 100 := by grind

private theorem sqrt_lower_from_gram_defect (g s0 : Rat)
    (hg : g < 1 / 100) (hs0_nn : 0 ≤ s0) (hs0_gram : 1 - g ≤ s0 * s0) :
    (99 / 100 : Rat) < s0 := by
  have hsq : (99 / 100 : Rat) * (99 / 100) < s0 * s0 := by
    have h1 := gram_defect_sqrt_lower
    grind
  by_cases h : (99 / 100 : Rat) < s0
  · exact h
  · have hle : s0 ≤ 99 / 100 := by grind
    have hm := Rat.mul_nonneg (a := 99 / 100 - s0) (b := 99 / 100 + s0) (by grind) (by grind)
    grind

/-- Weyl singular-value lower bound: `s0 > 99/100` and `e < 1/10` give `sigma_min > 89/100`. -/
theorem sigma_min_gt_89_hundredths (s0 e sMin : Rat)
    (hs0 : (99 / 100 : Rat) < s0) (he : e < 1 / 10) (hWeyl : s0 - e ≤ sMin) :
    (89 / 100 : Rat) < sMin := by grind

/-- `(89/100)^3 = 704969/1000000 > 1/2`. -/
theorem cube_89_hundredths_gt_half :
    (1 / 2 : Rat) < (89 / 100 : Rat) * (89 / 100) * (89 / 100) := by grind

/-- Coordinate norm bound `||z||_2 < 2` from `sigma_min(W') > 89/100`, `sigma_min(V') > 89/100`,
and `sigma_min(W')^2 * sigma_min(V') * ||z||_2 ≤ 1`. -/
theorem coord_norm_lt_two (sW sV zNorm : Rat)
    (hW : (89 / 100 : Rat) < sW) (hV : (89 / 100 : Rat) < sV)
    (_hz0 : 0 ≤ zNorm) (hUnit : sW * sW * sV * zNorm ≤ 1) :
    zNorm < 2 := by
  have hWsq : (89 / 100 : Rat) * (89 / 100) < sW * sW := by
    have hm := Rat.mul_nonneg (a := sW - 89 / 100) (b := sW + 89 / 100) (by grind) (by grind)
    have hp := Rat.mul_nonneg (a := sW - 89 / 100) (b := sW - 89 / 100) (by grind) (by grind)
    grind
  have hProd : (1 / 2 : Rat) < sW * sW * sV := by
    have h1 := Rat.mul_nonneg
      (a := sW * sW - (89 / 100 : Rat) * (89 / 100)) (b := sV) (by grind) (by grind)
    have h2 := Rat.mul_nonneg
      (a := (89 / 100 : Rat) * (89 / 100)) (b := sV - 89 / 100) (by grind) (by grind)
    have h3 := cube_89_hundredths_gt_half
    grind
  by_cases hz : zNorm < 2
  · exact hz
  · have hge : 2 ≤ zNorm := by grind
    have hm := Rat.mul_nonneg (a := sW * sW * sV - 1 / 2) (b := zNorm - 2) (by grind) (by grind)
    grind

-- ============================================================================
-- Section 4: Lemma `lem:quat-physical-trace` & Concrete 4-Component Target B2
-- ============================================================================

/-- Exact Lemma `lem:quat-physical-trace` contradiction over `Rat`:
`||z||_2 < 2`, `1 - d_T ||z||_2 ≤ |Tz|`, `|Tz|^3 ≤ (rem + ||L||_F d_Q) ||z||_2^3`,
`2 d_T < 1/2`, and `8 (rem + ||L||_F d_Q) < 1/8` are mutually inconsistent. -/
theorem physical_trace_cubic_contradiction
    (zNorm tzAbs dT dQ normL rem : Rat)
    (hz0 : 0 ≤ zNorm) (hz2 : zNorm < 2)
    (_htz0 : 0 ≤ tzAbs)
    (hdT0 : 0 ≤ dT) (hdQ0 : 0 ≤ dQ) (hL0 : 0 ≤ normL) (hrem0 : 0 ≤ rem)
    (hTraceLower : 1 - dT * zNorm ≤ tzAbs)
    (hCubicUpper : tzAbs * tzAbs * tzAbs ≤ (rem + normL * dQ) * (zNorm * zNorm * zNorm))
    (hTwoDt : 2 * dT < 1 / 2)
    (hBound : 8 * (rem + normL * dQ) < 1 / 8) :
    False := by
  have hdTz : dT * zNorm ≤ 2 * dT := by
    have hm := Rat.mul_nonneg hdT0 (b := 2 - zNorm) (by grind)
    grind
  have htz_gt_half : (1 / 2 : Rat) < tzAbs := by grind
  have htz_sq : (1 / 4 : Rat) < tzAbs * tzAbs := by
    have hm := Rat.mul_nonneg (a := tzAbs - 1 / 2) (b := tzAbs - 1 / 2) (by grind) (by grind)
    grind
  have htz_cube : (1 / 8 : Rat) < tzAbs * tzAbs * tzAbs := by
    have hm := Rat.mul_nonneg
      (a := tzAbs - 1 / 2)
      (b := tzAbs * tzAbs + tzAbs / 2 + 1 / 4 - 3 / 4)
      (by grind) (by grind)
    grind
  have hz_sq_nn : 0 ≤ zNorm * zNorm := rat_sq_nonneg zNorm
  have hz_sq_le : zNorm * zNorm ≤ 4 := by
    have hm := Rat.mul_nonneg (a := 2 - zNorm) (b := 2 + zNorm) (by grind) (by grind)
    grind
  have hz_cube_le : zNorm * zNorm * zNorm ≤ 8 := by
    have hm := Rat.mul_nonneg (a := 2 - zNorm) (b := zNorm * zNorm + 2 * zNorm + 4) (by grind) (by grind)
    grind
  have hc0 : 0 ≤ rem + normL * dQ := by
    have hm := Rat.mul_nonneg hL0 hdQ0
    grind
  have hupper : (rem + normL * dQ) * (zNorm * zNorm * zNorm) ≤ 8 * (rem + normL * dQ) := by
    have hm := Rat.mul_nonneg hc0 (b := 8 - zNorm * zNorm * zNorm) (by grind)
    grind
  grind

/-- Canonical Target B2 closed interval `[-1/1_000_000, +1/1_000_000]` has strictly positive length `1/500_000`. -/
def targetB2Eps : Rat := 1 / 1000000

theorem target_b2_interval_endpoints_and_length :
    -targetB2Eps < targetB2Eps ∧
    targetB2Eps - (-targetB2Eps) = 1 / 500000 ∧
    (0 : Rat) < 1 / 500000 := by
  simp only [targetB2Eps]
  grind

/-- Exact contiguous gluing of the 5-subinterval cover partitioning `[-1/200_000, +1/200_000]`. -/
theorem target_b2_five_subinterval_cover_gluing :
    let e := targetB2Eps
    (-5 * e = (-1 / 200000 : Rat)) ∧
    (5 * e = (1 / 200000 : Rat)) ∧
    (-5 * e < -3 * e ∧ -3 * e < -e ∧ -e < e ∧ e < 3 * e ∧ 3 * e < 5 * e) ∧
    (5 * e - (-5 * e) = (1 / 100000 : Rat)) ∧
    ((0 : Rat) < 1 / 100000) := by
  simp only [targetB2Eps]
  grind

/-- Exact outward-rounded rational certificate tuple emitted by
`omega_mub_math::quaternionic_obstructions::circles::certify_target_b2_canonical_interval`
on the closed interval `t ∈ [-1/1_000_000, +1/1_000_000]`. -/
structure TargetB2Cert where
  gW : Rat
  eW : Rat
  gV : Rat
  eV : Rat
  dT : Rat
  dQ : Rat
  normL : Rat
  rem : Rat
  cubeUpper : Rat

/-- Exact Rust-certified bounds for component `(l = 0, sign = +1)`. -/
def certL0Pos : TargetB2Cert :=
  { gW := 1 / 50000000000000
    eW := 81649793 / 50000000000000
    gV := 1 / 20000000000000
    eV := 3013106041 / 50000000000000
    dT := 1905849361 / 10000000000000
    dQ := 42184755661 / 100000000000000
    normL := 1325006806952611 / 100000000000000
    rem := 7 / 25000000000000
    cubeUpper := 55895088403257691040980871 / 1250000000000000000000000000 }

/-- Exact Rust-certified bounds for component `(l = 0, sign = -1)`. -/
def certL0Neg : TargetB2Cert :=
  { gW := 1 / 50000000000000
    eW := 81649793 / 50000000000000
    gV := 3 / 50000000000000
    eV := 160321777 / 2500000000000
    dT := 20218474393 / 100000000000000
    dQ := 22445768493 / 50000000000000
    normL := 331251701738149 / 25000000000000
    rem := 7 / 25000000000000
    cubeUpper := 7435199010476778160339457 / 156250000000000000000000000 }

/-- Exact Rust-certified bounds for component `(l = 1, sign = +1)`. -/
def certL1Pos : TargetB2Cert :=
  { gW := 1 / 50000000000000
    eW := 32659917 / 20000000000000
    gV := 3 / 50000000000000
    eV := 2698459783 / 50000000000000
    dT := 1717060989 / 10000000000000
    dQ := 37779456451 / 100000000000000
    normL := 1325006806952637 / 100000000000000
    rem := 7 / 25000000000000
    cubeUpper := 50058036963345713561111287 / 1250000000000000000000000000 }

/-- Exact Rust-certified bounds for component `(l = 1, sign = -1)`. -/
def certL1Neg : TargetB2Cert :=
  { gW := 1 / 50000000000000
    eW := 32659917 / 20000000000000
    gV := 1 / 20000000000000
    eV := 2430937997 / 50000000000000
    dT := 3891368483 / 25000000000000
    dQ := 4254244917 / 12500000000000
    normL := 1325006806952613 / 100000000000000
    rem := 27 / 100000000000000
    cubeUpper := 5636903473806054115118121 / 156250000000000000000000000 }

def targetB2CertFor : Fin 4 → TargetB2Cert
  | ⟨0, _⟩ => certL0Pos
  | ⟨1, _⟩ => certL0Neg
  | ⟨2, _⟩ => certL1Pos
  | ⟨3, _⟩ => certL1Neg

def certValid (c : TargetB2Cert) : Prop :=
  0 ≤ c.gW ∧ c.gW < 1 / 100 ∧
  0 ≤ c.eW ∧ c.eW < 1 / 10 ∧
  0 ≤ c.gV ∧ c.gV < 1 / 100 ∧
  0 ≤ c.eV ∧ c.eV < 1 / 10 ∧
  0 ≤ c.dT ∧ 2 * c.dT < 1 / 2 ∧
  0 ≤ c.dQ ∧ 0 ≤ c.normL ∧ 0 ≤ c.rem ∧
  (3 : Rat) *
      (c.eW * ((2 : Rat) * ((1 : Rat) + c.gW) + c.eW) * ((1 : Rat) + c.gV + c.eV) +
        ((1 : Rat) + c.gW) * ((1 : Rat) + c.gW) * c.eV) +
    (3 : Rat) / 100000000000000 ≤ c.dT ∧
  (7 : Rat) / 2 * c.eV * ((2 : Rat) * ((1 : Rat) + c.gV) + c.eV) +
    (53 : Rat) / 100000000000000 ≤ c.dQ ∧
  8 * (c.rem + c.normL * c.dQ) = c.cubeUpper ∧
  c.cubeUpper < 1 / 8 ∧
  (7 / 100 : Rat) < 1 / 8 - c.cubeUpper

theorem target_b2_l0_pos_certified : certValid certL0Pos := by
  simp only [certValid, certL0Pos]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, by grind⟩

theorem target_b2_l0_neg_certified : certValid certL0Neg := by
  simp only [certValid, certL0Neg]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, by grind⟩

theorem target_b2_l1_pos_certified : certValid certL1Pos := by
  simp only [certValid, certL1Pos]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, by grind⟩

theorem target_b2_l1_neg_certified : certValid certL1Neg := by
  simp only [certValid, certL1Neg]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, by grind⟩

/-- All 4 equal-sign components `(0,+1), (0,-1), (1,+1), (1,-1)` satisfy every exact
inter-stage perturbation inequality and hypothesis of Lemma `lem:quat-physical-trace`
with strict margin `> 7/100` below `1/8`. -/
theorem target_b2_four_components_certified (idx : Fin 4) :
    certValid (targetB2CertFor idx) := by
  rcases idx with ⟨n, hn⟩
  match n with
  | 0 => exact target_b2_l0_pos_certified
  | 1 => exact target_b2_l0_neg_certified
  | 2 => exact target_b2_l1_pos_certified
  | 3 => exact target_b2_l1_neg_certified

/-- End-to-end Target B2 elimination theorem over `Rat` on the closed interval
`t ∈ [-1/1_000_000, +1/1_000_000]` (including BOTH endpoints!) across all 4 equal-sign
components of `v = iu`. Combines the Lean-proved closed-interval Cayley bra perturbation
bound (`bra_delta_op_sq_on_closed_interval`), the `gW`/`gV < 1/100` Gram-defect lower bound
(`gram_defect_sqrt_lower`), the explicit Stage 1–2 Rust exact-rational kernel-perturbation
bridge `hBraToCert`, and Lemma `lem:quat-physical-trace`. -/
theorem target_b2_no_third_ray_on_closed_interval
    (idx : Fin 4) (t : Rat)
    (hlo : -targetB2Eps ≤ t) (hhi : t ≤ targetB2Eps)
    (sW0 sV0 sW sV zNorm tzAbs : Rat)
    (hsW0_nn : 0 ≤ sW0) (hsW0_gram : 1 - (targetB2CertFor idx).gW ≤ sW0 * sW0)
    (hsV0_nn : 0 ≤ sV0) (hsV0_gram : 1 - (targetB2CertFor idx).gV ≤ sV0 * sV0)
    (hBraToCert :
      braDeltaOpSq (cayleyChordSq t) ≤ (4 * targetB2Eps) * (4 * targetB2Eps) →
        sW0 - (targetB2CertFor idx).eW ≤ sW ∧ sV0 - (targetB2CertFor idx).eV ≤ sV)
    (hz0 : 0 ≤ zNorm) (htz0 : 0 ≤ tzAbs)
    (hUnit : sW * sW * sV * zNorm ≤ 1)
    (hTraceLower : 1 - (targetB2CertFor idx).dT * zNorm ≤ tzAbs)
    (hCubicUpper :
      tzAbs * tzAbs * tzAbs ≤
        ((targetB2CertFor idx).rem + (targetB2CertFor idx).normL * (targetB2CertFor idx).dQ) *
          (zNorm * zNorm * zNorm)) :
    False := by
  have hChord : braDeltaOpSq (cayleyChordSq t) ≤ (4 * targetB2Eps) * (4 * targetB2Eps) :=
    bra_delta_op_sq_on_closed_interval targetB2Eps t (by simp [targetB2Eps]; grind) hlo hhi
  have ⟨hWeylW, hWeylV⟩ := hBraToCert hChord
  have hCert := target_b2_four_components_certified idx
  rcases hCert with
    ⟨_, hgW, _, heW, _, hgV, _, heV, hdT0, hTwoDt, hdQ0, hL0, hrem0, _, _, hEq, hLt, _⟩
  have hsW0 : (99 / 100 : Rat) < sW0 := sqrt_lower_from_gram_defect _ sW0 hgW hsW0_nn hsW0_gram
  have hsV0 : (99 / 100 : Rat) < sV0 := sqrt_lower_from_gram_defect _ sV0 hgV hsV0_nn hsV0_gram
  have hsW : (89 / 100 : Rat) < sW := sigma_min_gt_89_hundredths sW0 _ sW hsW0 heW hWeylW
  have hsV : (89 / 100 : Rat) < sV := sigma_min_gt_89_hundredths sV0 _ sV hsV0 heV hWeylV
  have hz2 : zNorm < 2 := coord_norm_lt_two sW sV zNorm hsW hsV hz0 hUnit
  have hBound :
      8 * ((targetB2CertFor idx).rem + (targetB2CertFor idx).normL * (targetB2CertFor idx).dQ) <
        1 / 8 := by
    rw [hEq]; exact hLt
  exact physical_trace_cubic_contradiction
    zNorm tzAbs (targetB2CertFor idx).dT (targetB2CertFor idx).dQ
    (targetB2CertFor idx).normL (targetB2CertFor idx).rem
    hz0 hz2 htz0 hdT0 hdQ0 hL0 hrem0 hTraceLower hCubicUpper hTwoDt hBound

-- ============================================================================
-- Section 5: Explicit Boundary Negative-Control Theorems (Non-Vacuous Tightness)
-- ============================================================================

/-- At the exact boundary `2*dT = 1/2` (`dT = 1/4`), `z = 2`, `|Tz| = 1/2`, `rem = 1/64`,
`8 * rem = 1/8`, BOTH inequalities hold with equality (no contradiction is forced). -/
theorem boundary_equality_at_half_and_one_eighth :
    let dT : Rat := 1 / 4
    let zNorm : Rat := 2
    let tzAbs : Rat := 1 / 2
    let rem : Rat := 1 / 64
    2 * dT = 1 / 2 ∧
    8 * rem = 1 / 8 ∧
    1 - dT * zNorm = tzAbs ∧
    tzAbs * tzAbs * tzAbs = rem * (zNorm * zNorm * zNorm) := by grind

/-- Relaxing `8 * (rem + normL * dQ) < 1/8` to `133/1000` (with strict `zNorm < 2` and
strict `2 * dT < 1/2`) permits a consistent rational witness satisfying both inequalities. -/
theorem neg_control_relaxing_one_eighth_permits_strict_z_lt_2_model :
    let zNorm : Rat := 199 / 100
    let dT : Rat := 249 / 1000
    let rem : Rat := 1 / 64 + 1 / 1000
    let tzAbs : Rat := 50449 / 100000
    zNorm < 2 ∧
    2 * dT < 1 / 2 ∧
    1 / 8 < 8 * rem ∧
    1 - dT * zNorm ≤ tzAbs ∧
    tzAbs * tzAbs * tzAbs ≤ rem * (zNorm * zNorm * zNorm) := by grind

/-- Relaxing `2 * dT < 1/2` to `51/100` (with strict `zNorm < 2` and strict `8 * rem < 1/8`)
permits a consistent rational witness satisfying both inequalities. -/
theorem neg_control_relaxing_two_dT_half_permits_strict_z_lt_2_model :
    let zNorm : Rat := 199 / 100
    let dT : Rat := 255 / 1000
    let rem : Rat := 155 / 10000
    let tzAbs : Rat := 49255 / 100000
    zNorm < 2 ∧
    1 / 2 < 2 * dT ∧
    8 * rem < 1 / 8 ∧
    1 - dT * zNorm ≤ tzAbs ∧
    tzAbs * tzAbs * tzAbs ≤ rem * (zNorm * zNorm * zNorm) := by grind

/-- A forged certificate with `eW = 9/100`, `eV = 9/100`, `dT = 0`, `dQ = 0` fails `certValid`
because it violates the inter-stage perturbation bounds linking `(gW, eW, gV, eV)` to `dT, dQ`. -/
theorem neg_control_forged_cert_violates_interstage_bounds :
    let forgedCert : TargetB2Cert :=
      { gW := 0
        eW := 9 / 100
        gV := 0
        eV := 9 / 100
        dT := 0
        dQ := 0
        normL := 0
        rem := 0
        cubeUpper := 0 }
    ¬ certValid forgedCert := by
  dsimp only
  intro h
  simp only [certValid] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDtBound, _, _, _, _⟩
  grind

/-- A zero-length interval (`eps = 0`) fails positive length `0 < 2 * eps`. -/
theorem neg_control_zero_length_interval_fails_positive_length :
    ¬ ((0 : Rat) < 2 * 0) := by grind

/-- Contrast against `circle_orth_triangle_free`: `K_3` contains an explicit triangle. -/
theorem neg_control_triangle_graph_has_clique_three :
    let k3Orth (a b : Fin 3) : Bool := a != b
    k3Orth 0 1 = true ∧ k3Orth 1 2 = true ∧ k3Orth 0 2 = true := by decide

end MUB.QuaternionicObstructions
