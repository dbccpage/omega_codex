import WitnessedDifference.CycleL1Minimum

/-!
# Minkowski repair on two lines: l1, squared l2 and linf minima and their attainment sets

Source: LGGR (local_green_global_red_lggr) at revision
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, paths
`papers/050_lggr_v_local_green_global_red/lean4/minkowski_repair.lean` (namespace
`MinkowskiRepair`: `diag_l1_ge`, `diag_l1_iff`, `diag_l2_cleared`, `diag_l2_sq_iff`,
`diag_l2_sq_ge`, `diag_linf_iff`, `diag_zero_l1_iff`, `diag_zero_l2_iff`,
`diag_zero_linf_iff`, `diag_vanish_iff`, `r2_l1_iff`, `r2_l2_sq`, `r2_l2_sq_iff`,
`r2_linf_iff`, `skew_l1_ge`, `skew_l1_iff`, `skew_l2_cleared`, `skew_l2_sq_iff`,
`skew_l2_sq_ge`, `skew_linf_iff`, `skew_vanish_iff`, `skew_points_coincide_iff`,
`skew_pair_values`, `skew_zero_l1_iff`, `skew_zero_l2_iff`, `skew_zero_linf_iff`) and
`papers/050_lggr_v_local_green_global_red/lean4/observer_visibility.lean` (namespace
`ObserverVisibility.QuotientWitness`: `d0`, `omega`, `massL1`, `repair_mass_ge_two`,
`repair_mass_attained`, `omega_not_exact`; and the surrounding
`ObserverVisibility.MinkowskiQuotient` block, read for context). This module is a Lean 4.33
core-only reconstruction, not a copy: definitions, statements and proofs are written anew.

Layer: structural obstruction over a stated finite class, with exact attainment. A
cochain `omega = (a, b)` off the repair line cannot be repaired to zero, and the least
residual is stated exactly for three cost measures. It is not an operational
specification, not a performed witnessing, and not a statement about any real-valued
norm, continuum or physical system.

Carrier and minima. A cochain is a pair `(a, b) : Int × Int`. The diagonal repair line
is `diagLine alpha = (-alpha, -alpha)` (the image of the scalar coupled coboundary of the
legacy); the skew line is `skewLine alpha = (-alpha, -2 alpha)`. The residual of repair
`alpha` is `resid omega (line alpha) = omega - line alpha`. For every minimum below:
* TASK: repair the cochain `(a, b)` by subtracting one element of the stated repair line.
* COMPARISON CLASS: every repair parameter `alpha` on that line (integer `alpha` at a
  common denominator of the data; see the rational reading below).
* COST MEASURE: one of `l1 r = |r.1| + |r.2|`, `l2sq r = r.1 * r.1 + r.2 * r.2` (the
  squared Euclidean norm, no square root) or `linf r = max |r.1| |r.2|` of the residual.

Rational reading. All statements are over `Int` with cleared denominators, so they cover
rational data only. For rational `a`, `b`, `alpha` with a common denominator `d > 0`,
multiplying by `d` turns every cost and every attainment condition below into the same
statement on `d a`, `d b`, `d alpha` (the costs are homogeneous of degree one, or two for
`l2sq`). A minimiser with a denominator 2, 3 or 5 is an integer repair after the data
are scaled by that factor; the `*_attained` theorems state exactly that, and
`diag_linf_needs_half` shows that without the scaling no integer repair attains. No
real-valued infimum and no square root is stated.

Content, diagonal line.
* `diag_l1_ge`, `diag_l1_iff`: every repair leaves `l1` at least `|a - b|`, with
  equality exactly on `-max a b <= alpha <= -min a b`. The lower bound is derived from the
  imported `CycleL1Minimum.cycle_unit_minimum` at `k = 2` through `diag_l1_eq_cycle_cost`.
* `diag_l2_cleared`, `diag_l2_ge`, `diag_l2_iff`: `2 l2sq = (2 alpha + a + b)^2 + (a - b)^2`,
  so `(a - b)^2 <= 2 l2sq` with equality exactly at `2 alpha = -(a + b)`.
* `diag_linf_ge`, `diag_linf_iff`: `|a - b| <= 2 linf` with equality exactly at
  `2 alpha = -(a + b)`.
* `diag_attained`: `alpha = -a` attains `l1`; on the doubled data `(2a, 2b)` the midpoint
  `-(a + b)` attains `l2sq` and `linf`. `diag_mid_attains_all`: the midpoint lies in the
  `l1` attainment interval as well.
* `diag_zero_l1_iff`, `diag_zero_l2_iff`, `diag_zero_linf_iff`: the zero repair is optimal
  iff `a * b <= 0` (for `l1`), iff `a + b = 0` (for `l2sq` and for `linf`).
* `diag_vanish_iff`: the common minimum `|a - b|` is zero iff `(a, b)` lies on the line.

Content, skew line.
* `skew_l1_ge_weighted`: the legacy-strength bound `|2a - b| <= 2 |r.1| + |r.2|` on the
  residual `r`; `skew_l1_ge` is its consequence `|2a - b| <= 2 l1`.
* `skew_l1_iff`: `2 l1 = |2a - b|` exactly at `2 alpha = -b`.
* `skew_l2_cleared`, `skew_l2_ge`, `skew_l2_iff`:
  `5 l2sq = (5 alpha + a + 2b)^2 + (2a - b)^2`, so `(2a - b)^2 <= 5 l2sq`, equality exactly
  at `5 alpha = -(a + 2b)`.
* `skew_linf_ge`, `skew_linf_iff`: `|2a - b| <= 3 linf`, equality exactly at
  `3 alpha = -(a + b)`.
* `skew_attained`: the three minimisers are integer repairs on the data scaled by 2, 5, 3.
* `skew_zero_l1_iff`, `skew_zero_l2_iff`, `skew_zero_linf_iff`: the zero repair is
  optimal iff `b = 0`, `a + 2b = 0`, `a + b = 0` respectively.
* `skew_vanish_iff`: the cleared minimum `|2a - b|` is zero iff `(a, b)` is on the line.
* `skew_common_minimiser_iff`: one repair attains all three minima iff `b = 2a`.

Content, the `(1, -1)` instance on the diagonal (the legacy repair-mass-2 witness).
* `omega_not_exact`: `(1, -1)` is not on the diagonal line.
* `repair_mass_ge_two_scaled`, `repair_mass_set_scaled`: for `(d, -d)` every repair leaves
  `l1` at least `2 |d|`, with equality exactly when `|alpha| <= |d|`; at `d = 1`,
  `repair_mass_ge_two` and `repair_mass_attained` give the minimum `2`, attained at `0`.
* `r2_l2_iff`, `r2_linf_iff`: on `(d, -d)` the `l2sq` minimum `2 d^2` and the `linf`
  minimum `|d|` are attained only at `alpha = 0`.

Decided fixtures: `skew_pair_values` (for `(1, -1)` on the skew line the three minima are
`3/2`, `9/5`, `1` with minimisers `1/2`, `1/5`, `0`, in cleared form) and
`skew_pair_no_common_minimiser`. Negative fixtures: `l1_set_wider_than_l2`
(`alpha = 1` attains `l1` on `(1, -1)` but not `l2sq`, so the hypothesis of
`diag_mid_attains_all` cannot be weakened to `l1` optimality) and `diag_linf_needs_half`
(on `(1, 0)` no integer repair attains `2 linf = |a - b|`, so the scaling in
`diag_attained` is needed).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `chosen_carrier_int_pair`: cochains and repair images are `Int × Int`; one repair
  parameter per line; the two lines `(-1, -1)` and `(-1, -2)` are chosen data.
* `cleared_denominators`: rational data are read through a common denominator, stated in
  prose above and not formalised; no `Rat` is used (core `Rat` lemmas such as
  `Rat.mul_nonneg`, `Rat.abs_neg` and `grind` on `Rat` depend on `Classical.choice` on
  4.33). Main already has a choice-free rational field,
  `WitnessedDifference.FiniteHermitianization.Q` (a quotient of `RawRat`, axioms within
  `propext` and `Quot.sound`); it is not used here, and a version of these statements
  over `Q` is open (see the end of the next paragraph).
* `S5_additive_cost_target` for the `l1` cost, inherited through `CycleL1Minimum`.
* Squares are written `x * x`; `|x|` is `Int.natAbs` (a `Nat`), cast to `Int` where an
  `Int` comparison is stated.

Differences from the legacy. (1) The legacy works over `Rat` with `grind` on Lean 4.35;
here `Int` with cleared denominators, so every attainment point `-(a + b)/2`,
`-b/2`, `-(a + 2b)/5`, `-(a + b)/3` becomes a linear equation (`2 alpha = -(a + b)`, ...),
and the infimum values `|a - b|/2`, `(a - b)^2/2`, `|2a - b|/2`, ... become the scaled
equalities `2 linf = |a - b|`, `2 l2sq = (a - b)^2`, `2 l1 = |2a - b|`, ...; covers
rational data only. (2) The legacy `diag_vanish_iff`/`skew_vanish_iff` read "all three
infimum values are zero iff `a = b`" (resp. `b = 2a`); here the cleared minimum is zero
iff the cochain lies on the line, an existential on the line itself. (3) The legacy
`skew_points_coincide_iff` compares the three rational minimiser formulas; here
`skew_common_minimiser_iff` asks for one repair attaining all three minima. (4) The
legacy `QuotientWitness` is over the reals with `Fin 2 -> Real`; here the pair `(1, -1)`
on `Int × Int`, plus the scaled form `(d, -d)` that covers rational repairs `alpha / d`.
(5) The `l1` lower bound on the diagonal is already on main as
`CycleL1Minimum.cycle_unit_minimum` at `k = 2` (also `RelativePhaseWitness.two_edge_minimum`);
it is imported and translated, not rebuilt. New here: the attainment interval, the
`l2sq` and `linf` minima, the skew line and the `(1, -1)` instance.
Carried in restated form: `sq_eq_zero_iff` and `sq_nonneg` (as `sq_eq_zero`, `sq_nonneg` on
`Int`), `r2_l2_sq` (folded into `r2_l2_iff`), `r2_l1_iff` (as `repair_mass_set_scaled`).
Not carried: 35 legacy order and absolute-value helper lemmas over `Rat`
(`two_nonneg`, `two_ne_zero`, `two_pos`, `nonneg_neg_of_nonpos`, `add_nonpos`,
`sub_nonneg_of_le`, `le_abs_self`, `neg_abs_le_self`, `abs_le_of_bounds`, `abs_add_le`,
`abs_two_mul`, `nat_inv_nonneg`, `inv_two_nonneg`, `div_two_nonneg`, `div_ofNat_nonneg`,
`abs_div_ofNat`, `abs_div_two`, `max_eq_right`, `max_eq_left`, `min_eq_left`,
`min_eq_right`, `le_max_left`, `le_max_right`, `min_le_left`, `min_le_right`, `max_self`,
`max_add_min`, `max_sub_min`, `abs_align_iff`,
`two_mul_add_nonneg_eq_zero`, `mul_le_zero_of_neg_two_mul_nonneg`,
`neg_of_abs_eq_and_mul_nonpos`, `skew_loose`, `diag_l1_not_above`, `diag_l1_not_below`)
whose content `omega` supplies on `Int`; the real-valued `MinkowskiQuotient` norm chain
`linf <= l2 <= l1 <= sqrt(n) l2`, its permutation, sign-flip and triangle lemmas, and
every statement with `Real.sqrt`; any repair space of dimension above one; any line other
than the two chosen ones. Open: the same statements over the choice-free
`FiniteHermitianization.Q`, or a bridge theorem reading them through `Q.mk` at a common
denominator.
-/

namespace WitnessedDifference.MinkowskiRepair

open WitnessedDifference.Obstruction
open WitnessedDifference.CycleL1Minimum

/-- Residual `omega - d` of a repair `d`. -/
def resid (omega d : Int × Int) : Int × Int := (omega.1 - d.1, omega.2 - d.2)

/-- `l1` mass of a pair. -/
def l1 (r : Int × Int) : Nat := r.1.natAbs + r.2.natAbs

/-- Squared Euclidean norm of a pair. -/
def l2sq (r : Int × Int) : Int := r.1 * r.1 + r.2 * r.2

/-- Supremum norm of a pair. -/
def linf (r : Int × Int) : Nat := max r.1.natAbs r.2.natAbs

/-- The diagonal repair line `(-alpha, -alpha)`. -/
def diagLine (alpha : Int) : Int × Int := (-alpha, -alpha)

/-- The skew repair line `(-alpha, -2 alpha)`. -/
def skewLine (alpha : Int) : Int × Int := (-alpha, -(2 * alpha))

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

theorem sq_eq_zero (x : Int) (h : x * x = 0) : x = 0 :=
  (Int.mul_eq_zero.mp h).elim id id

/-! ## Diagonal line -/

/-- Translation to the 2-cycle of `CycleL1Minimum`: claims `(a, -b)`, potential `alpha`
at vertex `0` and `0` at vertex `1`. -/
theorem diag_l1_eq_cycle_cost (a b alpha : Int) :
    (l1 (resid (a, b) (diagLine alpha)) : Int) =
      cost 2 (fun _ => 1) (pot [a, -b]) (fun i => if i = 0 then alpha else 0) := by
  show ((a - -alpha).natAbs + (b - -alpha).natAbs : Nat) =
    1 * qabs (a - (0 - alpha)) + (1 * qabs (-b - (alpha - 0)) + 0)
  unfold qabs
  split <;> split <;> omega

theorem diag_l1_ge (a b alpha : Int) :
    (a - b).natAbs ≤ l1 (resid (a, b) (diagLine alpha)) := by
  have h := (cycle_unit_minimum 2 (pot [a, -b])).1 (fun i => if i = 0 then alpha else 0)
  rw [← diag_l1_eq_cycle_cost] at h
  have hh : hol 2 (pot [a, -b]) = a - b := by
    show a + (-b + 0) = a - b
    omega
  rw [hh] at h
  unfold qabs at h
  split at h <;> omega

theorem diag_l1_iff (a b alpha : Int) :
    l1 (resid (a, b) (diagLine alpha)) = (a - b).natAbs ↔
      -max a b ≤ alpha ∧ alpha ≤ -min a b := by
  unfold l1 resid diagLine
  constructor
  · intro h
    exact ⟨by simp only at h; omega, by simp only at h; omega⟩
  · intro h
    have h1 := h.1
    have h2 := h.2
    simp only
    omega

theorem diag_l2_cleared (a b alpha : Int) :
    2 * l2sq (resid (a, b) (diagLine alpha)) =
      (2 * alpha + a + b) * (2 * alpha + a + b) + (a - b) * (a - b) := by
  unfold l2sq resid diagLine
  simp only [Int.sub_neg, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_comm,
    Int.mul_assoc, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem diag_l2_ge (a b alpha : Int) :
    (a - b) * (a - b) ≤ 2 * l2sq (resid (a, b) (diagLine alpha)) := by
  rw [diag_l2_cleared]
  have := sq_nonneg (2 * alpha + a + b)
  omega

theorem diag_l2_iff (a b alpha : Int) :
    2 * l2sq (resid (a, b) (diagLine alpha)) = (a - b) * (a - b) ↔ 2 * alpha = -(a + b) := by
  rw [diag_l2_cleared]
  constructor
  · intro h
    have h0 := sq_eq_zero (2 * alpha + a + b) (by omega)
    omega
  · intro h
    have h0 : 2 * alpha + a + b = 0 := by omega
    rw [h0, Int.zero_mul, Int.zero_add]

theorem diag_linf_ge (a b alpha : Int) :
    (a - b).natAbs ≤ 2 * linf (resid (a, b) (diagLine alpha)) := by
  unfold linf resid diagLine
  simp only
  omega

theorem diag_linf_iff (a b alpha : Int) :
    2 * linf (resid (a, b) (diagLine alpha)) = (a - b).natAbs ↔ 2 * alpha = -(a + b) := by
  unfold linf resid diagLine
  simp only
  constructor
  · intro h
    omega
  · intro h
    omega

theorem diag_attained (a b : Int) :
    l1 (resid (a, b) (diagLine (-a))) = (a - b).natAbs ∧
      2 * l2sq (resid (2 * a, 2 * b) (diagLine (-(a + b)))) = (2 * a - 2 * b) * (2 * a - 2 * b) ∧
      2 * linf (resid (2 * a, 2 * b) (diagLine (-(a + b)))) = (2 * a - 2 * b).natAbs := by
  refine ⟨?_, ?_, ?_⟩
  · unfold l1 resid diagLine
    simp only
    omega
  · exact (diag_l2_iff (2 * a) (2 * b) (-(a + b))).mpr (by omega)
  · exact (diag_linf_iff (2 * a) (2 * b) (-(a + b))).mpr (by omega)

theorem diag_mid_attains_all (a b alpha : Int) (h : 2 * alpha = -(a + b)) :
    l1 (resid (a, b) (diagLine alpha)) = (a - b).natAbs ∧
      2 * l2sq (resid (a, b) (diagLine alpha)) = (a - b) * (a - b) ∧
      2 * linf (resid (a, b) (diagLine alpha)) = (a - b).natAbs := by
  refine ⟨(diag_l1_iff a b alpha).mpr ⟨?_, ?_⟩, (diag_l2_iff a b alpha).mpr h,
    (diag_linf_iff a b alpha).mpr h⟩
  · rw [Int.max_def]
    split <;> omega
  · rw [Int.min_def]
    split <;> omega

theorem diag_zero_l1_iff (a b : Int) :
    l1 (resid (a, b) (diagLine 0)) = (a - b).natAbs ↔ a * b ≤ 0 := by
  unfold l1 resid diagLine
  simp only [Int.neg_zero, Int.sub_zero]
  rcases Int.le_total 0 a with ha | ha <;> rcases Int.le_total 0 b with hb | hb
  · constructor
    · intro h
      have hz : a = 0 ∨ b = 0 := by omega
      rcases hz with hz | hz <;> simp [hz]
    · intro h
      have h0 : a * b = 0 := by have := Int.mul_nonneg ha hb; omega
      rcases Int.mul_eq_zero.mp h0 with hz | hz <;> omega
  · have := Int.mul_nonpos_of_nonneg_of_nonpos ha hb
    exact ⟨fun _ => this, fun _ => by omega⟩
  · have := Int.mul_nonpos_of_nonpos_of_nonneg ha hb
    exact ⟨fun _ => this, fun _ => by omega⟩
  · have hp : 0 ≤ a * b := by
      rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
    constructor
    · intro h
      have hz : a = 0 ∨ b = 0 := by omega
      rcases hz with hz | hz <;> simp [hz]
    · intro h
      have h0 : a * b = 0 := by omega
      rcases Int.mul_eq_zero.mp h0 with hz | hz <;> omega

theorem diag_zero_l2_iff (a b : Int) :
    2 * l2sq (resid (a, b) (diagLine 0)) = (a - b) * (a - b) ↔ a + b = 0 := by
  rw [diag_l2_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem diag_zero_linf_iff (a b : Int) :
    2 * linf (resid (a, b) (diagLine 0)) = (a - b).natAbs ↔ a + b = 0 := by
  rw [diag_linf_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem diag_vanish_iff (a b : Int) :
    (a - b).natAbs = 0 ↔ ∃ alpha, diagLine alpha = (a, b) := by
  constructor
  · intro h
    refine ⟨-a, ?_⟩
    unfold diagLine
    have : b = a := by omega
    rw [this, Int.neg_neg]
  · intro ⟨alpha, h⟩
    unfold diagLine at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    omega

/-! ## Skew line -/

/-- Legacy-strength skew bound: weight 2 on the first residual coordinate, 1 on the second. -/
theorem skew_l1_ge_weighted (a b alpha : Int) :
    (2 * a - b).natAbs ≤
      2 * (resid (a, b) (skewLine alpha)).1.natAbs + (resid (a, b) (skewLine alpha)).2.natAbs := by
  unfold resid skewLine
  simp only
  omega

theorem skew_l1_ge (a b alpha : Int) :
    (2 * a - b).natAbs ≤ 2 * l1 (resid (a, b) (skewLine alpha)) := by
  have h := skew_l1_ge_weighted a b alpha
  unfold l1
  omega

theorem skew_l1_iff (a b alpha : Int) :
    2 * l1 (resid (a, b) (skewLine alpha)) = (2 * a - b).natAbs ↔ 2 * alpha = -b := by
  unfold l1 resid skewLine
  simp only
  constructor
  · intro h
    omega
  · intro h
    omega

theorem skew_l2_cleared (a b alpha : Int) :
    5 * l2sq (resid (a, b) (skewLine alpha)) =
      (5 * alpha + a + 2 * b) * (5 * alpha + a + 2 * b) + (2 * a - b) * (2 * a - b) := by
  unfold l2sq resid skewLine
  simp only [Int.sub_neg, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_comm,
    Int.mul_assoc, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem skew_l2_ge (a b alpha : Int) :
    (2 * a - b) * (2 * a - b) ≤ 5 * l2sq (resid (a, b) (skewLine alpha)) := by
  rw [skew_l2_cleared]
  have := sq_nonneg (5 * alpha + a + 2 * b)
  omega

theorem skew_l2_iff (a b alpha : Int) :
    5 * l2sq (resid (a, b) (skewLine alpha)) = (2 * a - b) * (2 * a - b) ↔
      5 * alpha = -(a + 2 * b) := by
  rw [skew_l2_cleared]
  constructor
  · intro h
    have h0 := sq_eq_zero (5 * alpha + a + 2 * b) (by omega)
    omega
  · intro h
    have h0 : 5 * alpha + a + 2 * b = 0 := by omega
    rw [h0, Int.zero_mul, Int.zero_add]

theorem skew_linf_ge (a b alpha : Int) :
    (2 * a - b).natAbs ≤ 3 * linf (resid (a, b) (skewLine alpha)) := by
  unfold linf resid skewLine
  simp only
  omega

theorem skew_linf_iff (a b alpha : Int) :
    3 * linf (resid (a, b) (skewLine alpha)) = (2 * a - b).natAbs ↔ 3 * alpha = -(a + b) := by
  unfold linf resid skewLine
  simp only
  constructor
  · intro h
    omega
  · intro h
    omega

theorem skew_attained (a b : Int) :
    2 * l1 (resid (2 * a, 2 * b) (skewLine (-b))) = (2 * (2 * a) - 2 * b).natAbs ∧
      5 * l2sq (resid (5 * a, 5 * b) (skewLine (-(a + 2 * b)))) =
        (2 * (5 * a) - 5 * b) * (2 * (5 * a) - 5 * b) ∧
      3 * linf (resid (3 * a, 3 * b) (skewLine (-(a + b)))) = (2 * (3 * a) - 3 * b).natAbs :=
  ⟨(skew_l1_iff (2 * a) (2 * b) (-b)).mpr (by omega),
    (skew_l2_iff (5 * a) (5 * b) (-(a + 2 * b))).mpr (by omega),
    (skew_linf_iff (3 * a) (3 * b) (-(a + b))).mpr (by omega)⟩

theorem skew_zero_l1_iff (a b : Int) :
    2 * l1 (resid (a, b) (skewLine 0)) = (2 * a - b).natAbs ↔ b = 0 := by
  rw [skew_l1_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem skew_zero_l2_iff (a b : Int) :
    5 * l2sq (resid (a, b) (skewLine 0)) = (2 * a - b) * (2 * a - b) ↔ a + 2 * b = 0 := by
  rw [skew_l2_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem skew_zero_linf_iff (a b : Int) :
    3 * linf (resid (a, b) (skewLine 0)) = (2 * a - b).natAbs ↔ a + b = 0 := by
  rw [skew_linf_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem skew_vanish_iff (a b : Int) :
    (2 * a - b).natAbs = 0 ↔ ∃ alpha, skewLine alpha = (a, b) := by
  constructor
  · intro h
    refine ⟨-a, ?_⟩
    unfold skewLine
    have : b = 2 * a := by omega
    rw [this, Int.neg_neg, Int.mul_neg, Int.neg_neg]
  · intro ⟨alpha, h⟩
    unfold skewLine at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    omega

theorem skew_common_minimiser_iff (a b : Int) :
    (∃ alpha, 2 * l1 (resid (a, b) (skewLine alpha)) = (2 * a - b).natAbs ∧
        5 * l2sq (resid (a, b) (skewLine alpha)) = (2 * a - b) * (2 * a - b) ∧
        3 * linf (resid (a, b) (skewLine alpha)) = (2 * a - b).natAbs) ↔ b = 2 * a := by
  constructor
  · intro ⟨alpha, h1, _, h3⟩
    have e1 := (skew_l1_iff a b alpha).mp h1
    have e3 := (skew_linf_iff a b alpha).mp h3
    omega
  · intro h
    exact ⟨-a, (skew_l1_iff a b (-a)).mpr (by omega), (skew_l2_iff a b (-a)).mpr (by omega),
      (skew_linf_iff a b (-a)).mpr (by omega)⟩

/-! ## The `(1, -1)` instance on the diagonal -/

theorem omega_not_exact (alpha : Int) : diagLine alpha ≠ (1, -1) := by
  intro h
  unfold diagLine at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  omega

theorem repair_mass_ge_two_scaled (d alpha : Int) :
    2 * d.natAbs ≤ l1 (resid (d, -d) (diagLine alpha)) := by
  have h := diag_l1_ge d (-d) alpha
  omega

theorem repair_mass_set_scaled (d alpha : Int) :
    l1 (resid (d, -d) (diagLine alpha)) = 2 * d.natAbs ↔ alpha.natAbs ≤ d.natAbs := by
  unfold l1 resid diagLine
  simp only
  constructor
  · intro h
    omega
  · intro h
    omega

theorem repair_mass_ge_two (alpha : Int) : 2 ≤ l1 (resid (1, -1) (diagLine alpha)) :=
  repair_mass_ge_two_scaled 1 alpha

theorem repair_mass_attained : l1 (resid (1, -1) (diagLine 0)) = 2 := by decide

theorem r2_l2_iff (d alpha : Int) :
    l2sq (resid (d, -d) (diagLine alpha)) = 2 * (d * d) ↔ alpha = 0 := by
  have hc := diag_l2_cleared d (-d) alpha
  have hd : (d - -d) * (d - -d) = 4 * (d * d) := by
    simp only [Int.sub_neg, Int.add_mul, Int.mul_add]
    omega
  have hm : 2 * alpha + d + -d = 2 * alpha := by omega
  rw [hd, hm] at hc
  constructor
  · intro h
    have h0 := sq_eq_zero (2 * alpha) (by omega)
    omega
  · intro h
    subst h
    simp only [Int.mul_zero, Int.zero_add] at hc
    omega

theorem r2_linf_iff (d alpha : Int) :
    linf (resid (d, -d) (diagLine alpha)) = d.natAbs ↔ alpha = 0 := by
  unfold linf resid diagLine
  simp only
  constructor
  · intro h
    omega
  · intro h
    omega

/-! ## Fixtures -/

/-- `(1, -1)` on the skew line: `|2a - b| = 3`, so the minima are `3/2`, `9/5`, `1`
(cleared: `2 l1 = 3`, `5 l2sq = 9`, `3 linf = 3`), with minimisers `1/2`, `1/5`, `0`,
here as integer repairs on the data scaled by 2 and 5. -/
theorem skew_pair_values :
    (2 * (1 : Int) - (-1)).natAbs = 3 ∧
      2 * l1 (resid (2, -2) (skewLine 1)) = 6 ∧
      5 * l2sq (resid (5, -5) (skewLine 1)) = 225 ∧
      3 * linf (resid (1, -1) (skewLine 0)) = 3 := by
  decide

theorem skew_pair_no_common_minimiser :
    ¬ ∃ alpha, 2 * l1 (resid (1, -1) (skewLine alpha)) = (2 * (1 : Int) - (-1)).natAbs ∧
        5 * l2sq (resid (1, -1) (skewLine alpha)) = (2 * (1 : Int) - (-1)) * (2 * 1 - (-1)) ∧
        3 * linf (resid (1, -1) (skewLine alpha)) = (2 * (1 : Int) - (-1)).natAbs := by
  intro h
  exact absurd ((skew_common_minimiser_iff 1 (-1)).mp h) (by decide)

/-- `alpha = 1` attains the `l1` minimum on `(1, -1)` but not the `l2sq` minimum. -/
theorem l1_set_wider_than_l2 :
    l1 (resid (1, -1) (diagLine 1)) = 2 ∧ l2sq (resid (1, -1) (diagLine 1)) ≠ 2 := by
  decide

/-- On `(1, 0)` no integer repair attains `2 linf = |a - b| = 1`: the minimiser `-1/2` is
an integer repair only after the data are doubled. -/
theorem diag_linf_needs_half (alpha : Int) : 2 * linf (resid (1, 0) (diagLine alpha)) ≠ 1 := by
  unfold linf resid diagLine
  simp only
  omega

end WitnessedDifference.MinkowskiRepair
