import IntervalSoundness
import GlobalGapWitness
import QuantGapReduction
import QuantGapTriples
import QuantGapHeight
import QuantGapHeightProof

/-!
# MUB.QuantGapWitness (`Q6-BOUND`, `Q6-WITNESS`)

Formalizes Section 4 of `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/research/quantitative-gap/proof.md`:
1. `q6Eta := (10 : ℚ) ^ (-(6379 * (q6N : ℤ)))` and `q6_slack_ineq`:
   `181440 * q6Eta^2 < 10 ^ (-(12756 * q6N))`.
2. `exists_gt_two_eta_of_min_bound`: forces at least one of the 126 original
   probabilities to satisfy `|p_k - 1/6| > 2 * q6Eta`.
3. `selectWitnessIndex`, `selectWitnessIndex_some`, `selectWitnessIndex_sound`:
   fixed original-order `List.find?` selector on certified intervals of width `≤ q6Eta / 2`.
4. `Q6WitnessTerms`, `q6_global_gap_witness : GlobalGapWitness q6Eta`, and
   `q6_global_gap_witness_of_clock` (discharging the §3 multivariable elimination
   `Q6AlgebraicHeightTerms` unconditionally via `QuantGapHeightProof`, conditional only
   on `ExactTripleClockTerms`).

All proved lemmas use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MUB

open scoped BigOperators
open MUBN6Full

noncomputable section

/-- Admissible uniform rational discrepancy `η = 10^(-6379 * 9^156)`. -/
def q6Eta : ℚ := (10 : ℚ) ^ (-(6379 * (q6N : ℤ)))

theorem q6Eta_pos : 0 < q6Eta := by
  unfold q6Eta
  positivity

private lemma q6_slack_ineq_rat_gen (N : ℕ) (hN : 3 ≤ N) :
    (181440 : ℚ) * ((10 : ℚ) ^ (-(6379 * (N : ℤ)))) ^ 2 <
      (10 : ℚ) ^ (-(12756 * (N : ℤ))) := by
  have hsq : ((10 : ℚ) ^ (-(6379 * (N : ℤ)))) ^ 2 =
      (10 : ℚ) ^ (-(12758 * (N : ℤ))) := by
    rw [← zpow_natCast, ← zpow_mul]
    exact congrArg ((10 : ℚ) ^ ·) (by push_cast; ring)
  rw [hsq]
  have hlt6 : (181440 : ℚ) < (10 : ℚ) ^ (6 : ℕ) := by norm_num
  have h6le : (6 : ℤ) ≤ 2 * (N : ℤ) := by omega
  have hpow : (10 : ℚ) ^ (6 : ℕ) ≤ (10 : ℚ) ^ (2 * (N : ℤ)) := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 10) h6le
  have h181 : (181440 : ℚ) < (10 : ℚ) ^ (2 * (N : ℤ)) := lt_of_lt_of_le hlt6 hpow
  calc
    (181440 : ℚ) * (10 : ℚ) ^ (-(12758 * (N : ℤ)))
        < (10 : ℚ) ^ (2 * (N : ℤ)) * (10 : ℚ) ^ (-(12758 * (N : ℤ))) :=
          mul_lt_mul_of_pos_right h181 (zpow_pos (by norm_num) _)
    _ = (10 : ℚ) ^ (-(12756 * (N : ℤ))) := by
          rw [← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
          exact congrArg ((10 : ℚ) ^ ·) (by ring)

/-- Strict discrepancy inequality `181440 * η^2 < 10^(-12756 * N)` in `ℚ` (`Q6-BOUND`). -/
theorem q6_slack_ineq :
    (181440 : ℚ) * q6Eta ^ 2 < (10 : ℚ) ^ (-(12756 * (q6N : ℤ))) := by
  unfold q6Eta
  exact q6_slack_ineq_rat_gen q6N q6N_ge_three

private lemma cast_not_le_aux (q : ℚ) (N : ℕ)
    (h : (181440 : ℚ) * q ^ 2 < (10 : ℚ) ^ (-(12756 * (N : ℤ)))) :
    ¬ ((10 : ℝ) ^ (-(12756 * (N : ℤ))) ≤ (181440 : ℝ) * (q : ℝ) ^ 2) := by
  have hR : (((181440 : ℚ) * q ^ 2 : ℚ) : ℝ) <
      (((10 : ℚ) ^ (-(12756 * (N : ℤ))) : ℚ) : ℝ) := Rat.cast_lt.mpr h
  have hR' : (181440 : ℝ) * (q : ℝ) ^ 2 < (10 : ℝ) ^ (-(12756 * (N : ℤ))) := by
    simpa using hR
  exact not_le_of_gt hR'

/-- Real non-`≥` counterpart of `q6_slack_ineq` (`¬ (10^(-(12756*N)) ≤ 181440 * η^2)`). -/
theorem q6_slack_ineq_real_not_le :
    ¬ ((10 : ℝ) ^ (-(12756 * (q6N : ℤ))) ≤ (181440 : ℝ) * (q6Eta : ℝ) ^ 2) :=
  cast_not_le_aux q6Eta q6N q6_slack_ineq

/-- Any lower bound `10 * ∑_{k<126} (6 p_k - 1)^2 ≥ 10^(-12756 * N)` forces some
entry `k : Fin 126` to satisfy `|p_k - 1/6| > 2 * η`. -/
theorem exists_gt_two_eta_of_min_bound
    {B : Fin 4 → CMatrix} (_hU : ∀ a : Fin 4, (B a).conjTranspose * B a = 1)
    (hMin : (10 : ℝ) ^ (-(12756 * (q6N : ℤ))) ≤
      10 * ∑ k : Fin 126, (6 * origProb B (tupleAt k) - 1) ^ 2) :
    ∃ k : Fin 126, |origProb B (tupleAt k) - (1 : ℝ) / 6| > 2 * (q6Eta : ℝ) := by
  by_contra hNo
  push Not at hNo
  have hRewrite : 10 * ∑ k : Fin 126, (6 * origProb B (tupleAt k) - 1) ^ 2 =
      360 * ∑ k : Fin 126, (origProb B (tupleAt k) - (1 : ℝ) / 6) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hSum : ∑ k : Fin 126, (origProb B (tupleAt k) - (1 : ℝ) / 6) ^ 2 ≤
      126 * (4 * (q6Eta : ℝ) ^ 2) := by
    calc
      ∑ k : Fin 126, (origProb B (tupleAt k) - (1 : ℝ) / 6) ^ 2
          ≤ ∑ _k : Fin 126, (2 * (q6Eta : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk := hNo k
            rw [← sq_abs (origProb B (tupleAt k) - (1 : ℝ) / 6)]
            exact pow_le_pow_left₀ (abs_nonneg _) hk 2
      _ = 126 * (4 * (q6Eta : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hUpper : 10 * ∑ k : Fin 126, (6 * origProb B (tupleAt k) - 1) ^ 2 ≤
      (181440 : ℝ) * (q6Eta : ℝ) ^ 2 := by
    rw [hRewrite]
    linarith
  exact q6_slack_ineq_real_not_le (le_trans hMin hUpper)

-- ============================================================================
-- Section 2: Fixed Original-Order Interval Witness Selector (Q6-WITNESS)
-- ============================================================================

/-- Boolean test that rational interval `iv` lies strictly outside `[1/6 - δ, 1/6 + δ]`. -/
def outsideStrip (iv : RatInterval) (δ : ℚ) : Bool :=
  decide (1 / 6 + δ < iv.lo || iv.hi < 1 / 6 - δ)

/-- Fixed-order witness selector over the 126 retained probabilities. -/
def selectWitnessIndex (iv : Fin 126 → RatInterval) (δ : ℚ) : Option (Fin 126) :=
  (List.finRange 126).find? (fun k => outsideStrip (iv k) δ)

theorem selectWitnessIndex_some {B : Fin 4 → CMatrix}
    (hex : ∃ k : Fin 126, |origProb B (tupleAt k) - (1 : ℝ) / 6| > 2 * (q6Eta : ℝ))
    (iv : Fin 126 → RatInterval)
    (hmem : ∀ k : Fin 126, (iv k).mem (origProb B (tupleAt k)))
    (hwidth : ∀ k : Fin 126, (iv k).hi - (iv k).lo ≤ q6Eta / 2) :
    ∃ k : Fin 126, selectWitnessIndex iv q6Eta = some k := by
  obtain ⟨k₀, hk₀⟩ := hex
  have hOut : outsideStrip (iv k₀) q6Eta = true := by
    have hm := hmem k₀
    have hw : ((iv k₀).hi : ℝ) - ((iv k₀).lo : ℝ) ≤ (q6Eta : ℝ) / 2 := by
      exact_mod_cast hwidth k₀
    have hcase : origProb B (tupleAt k₀) > (1 : ℝ) / 6 + 2 * (q6Eta : ℝ) ∨
        origProb B (tupleAt k₀) < (1 : ℝ) / 6 - 2 * (q6Eta : ℝ) := by
      rcases lt_abs.mp hk₀ with hpos | hneg
      · left; linarith
      · right; linarith
    simp only [outsideStrip, decide_eq_true_eq, Bool.or_eq_true]
    rcases hcase with hhi | hlo
    · left
      have hloR : (1 : ℝ) / 6 + (q6Eta : ℝ) < ((iv k₀).lo : ℝ) := by
        have hposEta : (0 : ℝ) < (q6Eta : ℝ) := Rat.cast_pos.mpr q6Eta_pos
        linarith [hm.2, hw]
      refine Rat.cast_lt (K := ℝ).mp ?_
      push_cast
      exact hloR
    · right
      have hhiR : ((iv k₀).hi : ℝ) < (1 : ℝ) / 6 - (q6Eta : ℝ) := by
        have hposEta : (0 : ℝ) < (q6Eta : ℝ) := Rat.cast_pos.mpr q6Eta_pos
        linarith [hm.1, hw]
      refine Rat.cast_lt (K := ℝ).mp ?_
      push_cast
      exact hhiR
  cases hres : selectWitnessIndex iv q6Eta with
  | some k => exact ⟨k, rfl⟩
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hres k₀ (List.mem_finRange k₀)
    simp [hOut] at hnone

theorem selectWitnessIndex_sound {B : Fin 4 → CMatrix}
    (iv : Fin 126 → RatInterval) {δ : ℚ} {k : Fin 126}
    (hfind : selectWitnessIndex iv δ = some k)
    (hmem : (iv k).mem (origProb B (tupleAt k))) :
    let t := tupleAt k
    t.1 < t.2.1 ∧ |origProb B t - (1 : ℝ) / 6| > (δ : ℝ) := by
  have hpred : outsideStrip (iv k) δ = true :=
    List.find?_some (p := fun k => outsideStrip (iv k) δ) hfind
  simp only [outsideStrip, decide_eq_true_eq, Bool.or_eq_true] at hpred
  refine ⟨tupleAt_lt k, ?_⟩
  rcases hpred with hhi | hlo
  · have hloR : (1 : ℝ) / 6 + (δ : ℝ) < ((iv k).lo : ℝ) := by
      have h' : (((1 : ℚ) / 6 + δ : ℚ) : ℝ) < ((iv k).lo : ℝ) := Rat.cast_lt.mpr hhi
      simpa using h'
    have hgt : (δ : ℝ) < origProb B (tupleAt k) - (1 : ℝ) / 6 := by linarith [hmem.1]
    exact lt_of_lt_of_le hgt (le_abs_self _)
  · have hhiR : ((iv k).hi : ℝ) < (1 : ℝ) / 6 - (δ : ℝ) := by
      have h' : ((iv k).hi : ℝ) < (((1 : ℚ) / 6 - δ : ℚ) : ℝ) := Rat.cast_lt.mpr hlo
      simpa using h'
    have hgt : (δ : ℝ) < -(origProb B (tupleAt k) - (1 : ℝ) / 6) := by linarith [hmem.2]
    exact lt_of_lt_of_le hgt (neg_le_abs _)

-- ============================================================================
-- Section 3: Complete Q6-WITNESS Assembly -> GlobalGapWitness q6Eta
-- ============================================================================

/-- Complete `Terms` bundle for the `Q6-WITNESS` quantitative gap route:
imported CWT §III.1 + Sun Theorem 8.2 (`ExactTripleClockTerms`) together with
the §3 `G_t` face-perturbation and Laurent-determinant elimination producing
`Q6AlgebraicHeightTerms q6ResidualPoly`. -/
structure Q6WitnessTerms where
  clock : ExactTripleClockTerms
  heightOf :
    (∀ x : Cube156, 0 < evalReal q6ResidualPoly (fun i => (x i).val)) →
    Q6AlgebraicHeightTerms q6ResidualPoly

/-- Given any algebraic height terms certificate `hH` for `q6ResidualPoly` and four unitaries `B`,
extracts one retained probability index `k : Fin 126` whose deviation exceeds `2 * q6Eta`. -/
theorem exists_gt_two_eta_of_heightTerms
    (hH : Q6AlgebraicHeightTerms q6ResidualPoly)
    {B : Fin 4 → CMatrix} (hU : ∀ a : Fin 4, (B a).conjTranspose * B a = 1) :
    ∃ k : Fin 126, |origProb B (tupleAt k) - (1 : ℝ) / 6| > 2 * (q6Eta : ℝ) := by
  have hTenMu : (10 : ℝ) ^ (-(12756 * (q6N : ℤ))) ≤ 10 * hH.minVal :=
    ten_mu_ge_pow10 q6ResidualPoly hH
  have hB0_comm : B 0 * (B 0).conjTranspose = 1 :=
    mul_eq_one_comm.mp (hU 0)
  have hU0_left : ((B 0).conjTranspose).conjTranspose * (B 0).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact hB0_comm
  let A : CMatrix := (B 0).conjTranspose * B 1
  let B₂ : CMatrix := (B 0).conjTranspose * B 2
  let v : Coord → ℂ := fun i => ((B 0).conjTranspose * B 3) i 0
  have hA : A.conjTranspose * A = 1 := by
    dsimp [A]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 1),
      hU0_left, Matrix.one_mul, hU 1]
  have hB₂ : B₂.conjTranspose * B₂ = 1 := by
    dsimp [B₂]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 2),
      hU0_left, Matrix.one_mul, hU 2]
  have hB₃ : ((B 0).conjTranspose * B 3).conjTranspose * ((B 0).conjTranspose * B 3) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 3),
      hU0_left, Matrix.one_mul, hU 3]
  have hv_norm : ∑ i : Coord, Complex.normSq (v i) = 1 := by
    have h00 : ∑ i : Coord, star (v i) * v i = 1 := by
      have h := congrArg (fun M : CMatrix => M 0 0) hB₃
      rw [Matrix.mul_apply] at h
      simpa only [Matrix.conjTranspose_apply, v, Matrix.one_apply_eq] using h
    apply Complex.ofReal_injective
    push_cast
    calc
      ∑ i : Coord, (Complex.normSq (v i) : ℂ)
          = ∑ i : Coord, star (v i) * v i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
      _ = 1 := h00
  let x : Cube156 := fun k => ⟨encodeTriple A B₂ v k, encodeTriple_mem_cube hA hB₂ hv_norm k⟩
  have hx_min : hH.minVal ≤ evalReal q6ResidualPoly (encodeTriple A B₂ v) :=
    hH.hMinIsInf.1 x
  have hEval := evalReal_q6ResidualPoly_eq_input B hU
  dsimp only at hEval
  have hSumMin : (10 : ℝ) ^ (-(12756 * (q6N : ℤ))) ≤
      10 * ∑ k : Fin 126, (6 * origProb B (tupleAt k) - 1) ^ 2 := by
    rw [← hEval]
    linarith
  exact exists_gt_two_eta_of_min_bound hU hSumMin

/-- Constructs `GlobalGapWitness q6Eta` from any `Q6AlgebraicHeightTerms q6ResidualPoly` bundle. -/
theorem q6_global_gap_witness_of_heightTerms
    (hH : Q6AlgebraicHeightTerms q6ResidualPoly) : GlobalGapWitness q6Eta := by
  refine ⟨q6Eta_pos, fun B hU => ?_⟩
  obtain ⟨k, hk⟩ := exists_gt_two_eta_of_heightTerms hH hU
  have hetaPos : (0 : ℝ) < (q6Eta : ℝ) := Rat.cast_pos.mpr q6Eta_pos
  refine ⟨(tupleAt k).1, (tupleAt k).2.1, tupleAt_lt k, (tupleAt k).2.2.1, (tupleAt k).2.2.2, ?_⟩
  change |origProb B (tupleAt k) - (1 : ℝ) / 6| > (q6Eta : ℝ)
  linarith

/-- `Q6-WITNESS`: constructs `GlobalGapWitness q6Eta` from `Q6WitnessTerms`,
explicitly parameterized on the imported symmetry/single-ray and §3 algebraic elimination terms. -/
theorem q6_global_gap_witness (T : Q6WitnessTerms) : GlobalGapWitness q6Eta :=
  q6_global_gap_witness_of_heightTerms (T.heightOf (q6ResidualPoly_pos_on_cube T.clock))

/-- `Q6-WITNESS` with §3 algebraic height elimination unconditionally discharged
by `QuantGapHeightProof.q6ResidualPoly_heightTerms`: constructs `GlobalGapWitness q6Eta`
from `ExactTripleClockTerms` alone (`OrderThreeTripleSymmetry` + `SunTheorem82Terms`). -/
theorem q6_global_gap_witness_of_clock (hClock : ExactTripleClockTerms) :
    GlobalGapWitness q6Eta :=
  q6_global_gap_witness ⟨hClock, q6ResidualPoly_heightTerms⟩

end

end MUB
