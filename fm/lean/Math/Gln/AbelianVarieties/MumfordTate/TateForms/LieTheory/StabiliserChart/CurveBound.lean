import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.StabiliserChart.CurveInStabiliser

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section lmC51W2

open Polynomial

theorem rationalCurvePoint_apply (P : Matrix (Fin n) (Fin n) ℚ[X]) (q : ℚ[X]) (t : ℂ) (i j : Fin n) :
    rationalCurvePoint P q t i j = (aeval t q)⁻¹ * aeval t (P i j) := rfl

theorem differentiableAt_rationalCurvePoint_apply (P : Matrix (Fin n) (Fin n) ℚ[X]) (q : ℚ[X]) {t : ℂ} (ht : aeval t q ≠ 0)
    (i j : Fin n) : DifferentiableAt ℂ (fun t => rationalCurvePoint P q t i j) t := by
  have h : HasStrictDerivAt (fun t => rationalCurvePoint P q t i j) _ t :=
    ((hasStrictDerivAt_inv ht).comp t (Polynomial.hasStrictDerivAt_aeval q t)).mul
      (Polynomial.hasStrictDerivAt_aeval (P i j) t)
  exact HasDerivAt.differentiableAt (HasStrictDerivAt.hasDerivAt h)

theorem rationalCurvePoint_zero {X : Mat ℚ n} {P : Matrix (Fin n) (Fin n) ℚ[X]} {q : ℚ[X]} {c : ℚ}
    (hC : IsCurve X P q c) : rationalCurvePoint P q 0 = 1 := by
  obtain ⟨hq0, hP0, -, -⟩ := hC
  have hq : aeval (0 : ℂ) q = 1 := by rw [← coeff_zero_eq_aeval_zero', hq0, map_one]
  refine Matrix.ext fun i j => ?_
  rw [rationalCurvePoint_apply, hq, inv_one, one_mul, ← coeff_zero_eq_aeval_zero']
  have := congrFun (congrFun hP0 i) j
  simp only [Matrix.map_apply] at this
  rw [this, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem hasStrictDerivAt_rationalCurvePoint_apply {X : Mat ℚ n} {P : Matrix (Fin n) (Fin n) ℚ[X]} {q : ℚ[X]} {c : ℚ}
    (hC : IsCurve X P q c) (i j : Fin n) :
    HasStrictDerivAt (fun t => rationalCurvePoint P q t i j) ((c * X i j : ℚ) : ℂ) 0 := by
  have hz := congrFun (congrFun (rationalCurvePoint_zero hC) i) j
  obtain ⟨hq0, hP0, hP1, -⟩ := hC
  have hq : aeval (0 : ℂ) q = 1 := by rw [← coeff_zero_eq_aeval_zero', hq0, map_one]
  rw [rationalCurvePoint_apply, hq, inv_one, one_mul] at hz
  have h : HasStrictDerivAt (fun t => rationalCurvePoint P q t i j) _ 0 :=
    ((hasStrictDerivAt_inv (by rw [hq]; exact one_ne_zero)).comp (0 : ℂ)
    (Polynomial.hasStrictDerivAt_aeval q 0)).mul (Polynomial.hasStrictDerivAt_aeval (P i j) (0 : ℂ))
  have hd : ∀ p : ℚ[X], aeval (0 : ℂ) (derivative p) = (p.coeff 1 : ℂ) := fun p => by
    rw [← coeff_zero_eq_aeval_zero', coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one]
    exact eq_ratCast (algebraMap ℚ ℂ) _
  have h3 := congrFun (congrFun hP1 i) j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h3
  convert h using 1
  simp only [Function.comp_apply, Matrix.map_apply]
  rw [hd, hd, hq, hz, ← h3, Matrix.one_apply]
  split_ifs <;> push_cast <;> ring

theorem exists_norm_aeval_le_mul_of_coeff_zero (r : ℚ[X]) (hr : r.coeff 0 = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℂ, ‖t‖ ≤ 1 → ‖aeval t r‖ ≤ B * ‖t‖ := by
  obtain ⟨s, rfl⟩ := X_dvd_iff.2 hr
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun t : ℂ => aeval t s) (Polynomial.continuous_aeval s).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht => ?_⟩
  rw [map_mul, aeval_X, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((hB t ?_).trans (le_max_left _ _)) (norm_nonneg _)
  simpa using ht

theorem exists_nm_rationalCurvePoint_sub_one_le {X : Mat ℚ n} {P : Matrix (Fin n) (Fin n) ℚ[X]} {q : ℚ[X]} {c : ℚ}
    (hC : IsCurve X P q c) : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℂ, ‖t‖ ≤ δ →
      (1 / 2 ≤ ‖aeval t q‖ ∧ ‖aeval t q‖ ≤ 3 / 2) ∧ nm (rationalCurvePoint P q t - 1) ≤ K * ‖t‖ := by
  obtain ⟨hq0, hP0, -, -⟩ := hC
  have hq : aeval (0 : ℂ) q = 1 := by rw [← coeff_zero_eq_aeval_zero', hq0, map_one]
  obtain ⟨δ, hδ, hδq⟩ := Metric.continuousAt_iff.1 (Polynomial.continuous_aeval (R := ℚ) (A := ℂ) q).continuousAt
    (1 / 2) (by norm_num)
  have hr : ∀ i j, (P i j - if i = j then q else 0).coeff 0 = 0 := fun i j => by
    have := congrFun (congrFun hP0 i) j
    simp only [Matrix.map_apply, Matrix.one_apply] at this
    rw [coeff_sub, this]
    split_ifs <;> simp [hq0]
  choose B hB0 hB using fun i j => exists_norm_aeval_le_mul_of_coeff_zero _ (hr i j)
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
    2 * ∑ i, ∑ j, B i j,
    mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB0 i j),
    fun t ht => ?_⟩
  have ht1 : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have hqt : ‖aeval t q - 1‖ < 1 / 2 := by
    have := hδq (x := t) (by rw [dist_zero_right]; linarith [min_le_left (δ / 2) 1])
    rwa [dist_eq_norm, hq] at this
  have hlo : 1 / 2 ≤ ‖aeval t q‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - aeval t q)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hhi : ‖aeval t q‖ ≤ 3 / 2 := by
    have := norm_add_le (aeval t q - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  have hne : aeval t q ≠ 0 := fun h => by rw [h, norm_zero] at hlo; linarith
  have hent : ∀ i j, ‖(rationalCurvePoint P q t - 1) i j‖ ≤ 2 * B i j * ‖t‖ := fun i j => by
    have he : (rationalCurvePoint P q t - 1) i j = (aeval t q)⁻¹ * aeval t (P i j - if i = j then q else 0) := by
      rw [Matrix.sub_apply, rationalCurvePoint_apply, Matrix.one_apply, map_sub]
      split_ifs
      · field_simp
      · simp
    rw [he, norm_mul, norm_inv]
    have hinv : ‖aeval t q‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    calc ‖aeval t q‖⁻¹ * ‖aeval t (P i j - if i = j then q else 0)‖ ≤ 2 * (B i j * ‖t‖) :=
          mul_le_mul hinv (hB i j t ht1) (norm_nonneg _) two_pos.le
      _ = 2 * B i j * ‖t‖ := by ring
  calc nm (rationalCurvePoint P q t - 1) = ∑ i, ∑ j, ‖(rationalCurvePoint P q t - 1) i j‖ := rfl
    _ ≤ ∑ i, ∑ j, 2 * B i j * ‖t‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = (2 * ∑ i, ∑ j, B i j) * ‖t‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]

end lmC51W2

end MumfordTateTateForms
