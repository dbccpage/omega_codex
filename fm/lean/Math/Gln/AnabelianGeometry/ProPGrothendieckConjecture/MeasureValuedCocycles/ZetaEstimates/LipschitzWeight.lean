import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.NormAtPlaceLipschitz
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding NumberField.InfinitePlace
variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem wf_low (R : ℝ) (hR : 0 ≤ R) : ∃ δ : ℝ, 0 < δ ∧ ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 → ‖logMap x‖ ≤ R →
    ∀ w, δ * ‖x‖ ≤ normAtPlace w x := by
  let S : ℝ := (Fintype.card {w : InfinitePlace K // w ≠ w₀} + 1) * R
  refine ⟨Real.exp (-(2 * S)), Real.exp_pos _, fun x hx hl w => ?_⟩
  have hx' := mixedEmbedding.norm_ne_zero_iff.1 hx
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  set L := Real.log (mixedEmbedding.norm x) * (Module.finrank ℚ K : ℝ)⁻¹ with hL
  have c1 : ∀ v, |logMap x v| ≤ R := fun v => (norm_le_pi_norm (logMap x) v).trans hl
  have c0 : (0 : ℝ) ≤ Fintype.card {w : InfinitePlace K // w ≠ w₀} * R := by positivity
  have c2 : ∀ v, |(mult v : ℝ) * (Real.log (normAtPlace v x) - L)| ≤ S := by
    intro v
    by_cases hv : v = w₀
    · have z : ∑ v, (mult v : ℝ) * (Real.log (normAtPlace v x) - L) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← log_mixedEmbedding_norm_eq_sum hx', ← Finset.sum_mul, wf_sum, hL]
        field_simp
        ring
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_eq_zero_iff_eq_neg] at z
      rw [hv, z, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ R fun v _ => c1 v).trans ?_)
      rw [nsmul_eq_mul, Finset.card_univ]
      simp only [S]; linarith
    · refine (c1 ⟨v, hv⟩).trans ?_
      simp only [S]; linarith
  have c3 : ∀ v, |Real.log (normAtPlace v x) - L| ≤ S := fun v => by
    refine le_trans ?_ (c2 v)
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) one_le_mult
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := InfinitePlace K)) fun w => normAtPlace w x
  rw [norm_eq_sup'_normAtPlace, hv]
  have p : ∀ v, 0 < normAtPlace v x := fun v => lt_of_le_of_ne (normAtPlace_nonneg _ _) (hx' v).symm
  rw [← Real.exp_log (p v), ← Real.exp_log (p w), ← Real.exp_add, Real.exp_le_exp]
  linarith [abs_le.1 (c3 v), abs_le.1 (c3 w)]

open Classical in
theorem wf_lip {x y : mixedSpace K} {m : ℝ} (hm : 0 < m) (hx : ∀ w, m ≤ normAtPlace w x) (hy : ∀ w, m ≤ normAtPlace w y) :
    ‖logMap x - logMap y‖ ≤ 4 * (‖x - y‖ / m) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have c1 : ∀ w, |Real.log (normAtPlace w x) - Real.log (normAtPlace w y)| ≤ ‖x - y‖ / m := fun w =>
    (wf_log hm (hx w) (hy w)).trans (div_le_div_of_nonneg_right (wf_sub w x y) hm.le)
  have c2 : |Real.log (mixedEmbedding.norm x) * (Module.finrank ℚ K : ℝ)⁻¹ -
      Real.log (mixedEmbedding.norm y) * (Module.finrank ℚ K : ℝ)⁻¹| ≤ ‖x - y‖ / m := by
    rw [← sub_mul, abs_mul, abs_of_pos (inv_pos.2 hd), ← div_eq_mul_inv, div_le_iff₀ hd,
      log_mixedEmbedding_norm_eq_sum fun w => (hm.trans_le (hx w)).ne', log_mixedEmbedding_norm_eq_sum fun w => (hm.trans_le (hy w)).ne', ← Finset.sum_sub_distrib,
      ← wf_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [← mul_sub, abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (c1 w) (Nat.cast_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
  rw [Pi.sub_apply, logMap_apply, logMap_apply, ← mul_sub, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  have m2 : (mult w.1 : ℝ) ≤ 2 := by
    rw [mult]; split_ifs <;> norm_num
  have : 4 * (‖x - y‖ / m) = 2 * (2 * (‖x - y‖ / m)) := by ring
  rw [this]
  refine mul_le_mul m2 (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (by norm_num) <;> linarith [abs_le.1 (c1 w), abs_le.1 c2]

theorem weightFunctionExistence_holds : WeightFunctionExistence := by
  classical
  intro K _ _
  obtain ⟨W, R, C, hR, hC, h1, h2, h3, h4⟩ := wf_W K
  obtain ⟨δ, hδ, hl⟩ := wf_low (K := K) R hR
  let w : mixedSpace K → ℝ := fun x => if mixedEmbedding.norm x = 0 then 0 else W (logMap x)
  have w1 : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x => by
    simp only [w]; split_ifs
    · norm_num
    · exact h1 _
  have w2 : ∀ x, w x ≠ 0 → mixedEmbedding.norm x ≠ 0 ∧ ∀ v, δ * ‖x‖ ≤ normAtPlace v x := fun x hx => by
    have hn : mixedEmbedding.norm x ≠ 0 := fun h => hx (if_pos h)
    refine ⟨hn, hl x hn (h2 _ ?_)⟩
    simpa only [w, if_neg hn] using hx
  have w0 : ∀ x y, |w x - w y| ≤ 1 := fun x y => abs_le.2 ⟨by linarith [w1 x, w1 y], by linarith [w1 x, w1 y]⟩
  have w3 : ∀ x y, w x ≠ 0 → |w x - w y| * ‖x‖ ≤ (2 / δ + 8 * C / δ) * ‖x - y‖ := by
    intro x y hx
    obtain ⟨hn, hv⟩ := w2 x hx
    have x0 : 0 < ‖x‖ := norm_pos_iff.2 fun h => hn (by rw [h, map_zero])
    have q1 : 0 ≤ 2 / δ * ‖x - y‖ := by positivity
    have q2 : 0 ≤ 8 * C / δ * ‖x - y‖ := by positivity
    rw [add_mul]
    by_cases hc : δ * ‖x‖ / 2 ≤ ‖x - y‖
    · have : ‖x‖ ≤ 2 / δ * ‖x - y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
      linarith [mul_le_of_le_one_left x0.le (w0 x y)]
    · have hm : 0 < δ * ‖x‖ / 2 := by positivity
      have hy : ∀ v, δ * ‖x‖ / 2 ≤ normAtPlace v y := fun v => by linarith [hv v, abs_le.1 (wf_sub v x y)]
      have hny : mixedEmbedding.norm y ≠ 0 := mixedEmbedding.norm_ne_zero_iff.2 fun v => (hm.trans_le (hy v)).ne'
      have a := (h3 _ _).trans (mul_le_mul_of_nonneg_left (wf_lip (x := x) hm (fun v => by linarith [hv v]) hy) hC)
      have a2 := mul_le_mul_of_nonneg_right a x0.le
      have e : C * (4 * (‖x - y‖ / (δ * ‖x‖ / 2))) * ‖x‖ = 8 * C / δ * ‖x - y‖ := by
        field_simp
        ring
      simp only [w, if_neg hn, if_neg hny]
      linarith
  refine ⟨w, δ ^ Module.finrank ℚ K, 2 / δ + 8 * C / δ + 1, by positivity, w1, fun x hx => ?_, fun x y => ?_, fun x hx => ?_⟩
  · obtain ⟨hn, hv⟩ := w2 x hx
    refine ⟨fun h => hn (by rw [h, map_zero]), ?_⟩
    rw [← mul_pow, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, mixedEmbedding.norm_apply]
    exact Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => pow_le_pow_left₀ (by positivity) (hv v) _
  · rw [add_mul, one_mul]
    have n0 := norm_nonneg (x - y)
    by_cases hx : w x = 0
    · by_cases hy : w y = 0
      · rw [hx, hy, sub_self, abs_zero, zero_mul]; positivity
      · have a := w3 y x hy
        rw [abs_sub_comm, norm_sub_rev] at a
        have b : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa using norm_add_le y (x - y)
        have c := mul_le_mul_of_nonneg_left b (abs_nonneg (w x - w y))
        have d := mul_le_of_le_one_left n0 (w0 x y)
        linarith
    · linarith [w3 x y hx]
  · convert h4 (logMap x) using 2 with u
    simp only [w, norm_unit_smul, if_neg hx, logMap_unit_smul u hx]
end ProPGrothendieck.MeasureValuedCocycles
