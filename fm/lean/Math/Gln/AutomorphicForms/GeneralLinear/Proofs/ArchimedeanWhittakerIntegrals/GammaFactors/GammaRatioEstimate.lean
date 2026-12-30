import Mathlib

open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaQuotientBound

theorem up (m : ℕ) : ∀ u : ℂ, 1 ≤ |u.im| → ‖Gamma u‖ ≤ ‖Gamma (u + m)‖ := by
  induction m with
  | zero => intro u _; simp
  | succ m ih =>
    intro u hu
    have h0 : u ≠ 0 := by
      rintro rfl; simp at hu; linarith
    have h1 : 1 ≤ ‖u‖ := hu.trans (abs_im_le_norm u)
    have h2 := ih (u + 1) (by simpa using hu)
    rw [Gamma_add_one u h0, norm_mul] at h2
    have h3 : u + 1 + (m : ℂ) = u + ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h3] at h2
    refine le_trans ?_ h2
    nlinarith [norm_nonneg (Gamma u)]

theorem dn (n : ℕ) : ∀ w : ℂ, ‖(Gamma w)⁻¹‖ ≤ (‖w‖ + n) ^ n * ‖(Gamma (w + n))⁻¹‖ := by
  induction n with
  | zero => intro w; simp
  | succ n ih =>
    intro w
    have h2 := ih (w + 1)
    have h3 : w + 1 + (n : ℂ) = w + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h3] at h2
    have h4 : (Gamma w)⁻¹ = w * (Gamma (w + 1))⁻¹ := by
      have := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one w
      simpa [one_div] using this
    rw [h4, norm_mul]
    have h5 : ‖w + 1‖ + n ≤ ‖w‖ + ((n + 1 : ℕ) : ℝ) := by
      have := norm_add_le w 1
      simp at this; push_cast; linarith
    have h6 : ‖w‖ ≤ ‖w‖ + ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h7 : (‖w + 1‖ + n) ^ n ≤ (‖w‖ + ((n + 1 : ℕ) : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) h5 _
    calc ‖w‖ * ‖(Gamma (w + 1))⁻¹‖ ≤ ‖w‖ * ((‖w + 1‖ + n) ^ n * ‖(Gamma (w + ((n + 1 : ℕ) : ℂ)))⁻¹‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ (‖w‖ + ((n + 1 : ℕ) : ℝ)) * ((‖w‖ + ((n + 1 : ℕ) : ℝ)) ^ n * ‖(Gamma (w + ((n + 1 : ℕ) : ℂ)))⁻¹‖) := by
          refine mul_le_mul h6 (mul_le_mul_of_nonneg_right h7 (norm_nonneg _)) (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem beta_le {U V : ℂ} (hU : 1 ≤ U.re) (hV : 2 ≤ V.re) : ‖betaIntegral U V‖ ≤ 1 := by
  unfold betaIntegral
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun x : ℝ => (x : ℂ) ^ (U - 1) * (1 - (x : ℂ)) ^ (V - 1)) (fun x hx => ?_)
  · simpa using this
  · rw [uIoc_of_le zero_le_one] at hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1]
    have e : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    have hr : (V - 1).re ≠ 0 := by simp; linarith
    rw [e, norm_cpow_eq_rpow_re_of_nonneg (by linarith [hx.2]) hr]
    have h1 : x ^ (U - 1).re ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by simp; linarith)
    have h2 : (1 - x) ^ (V - 1).re ≤ 1 := Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) (by simp; linarith)
    have h3 : 0 ≤ x ^ (U - 1).re := Real.rpow_nonneg hx.1.le _
    have h4 : 0 ≤ (1 - x) ^ (V - 1).re := Real.rpow_nonneg (by linarith [hx.2]) _
    nlinarith

theorem quot {U V : ℂ} (hU : 1 ≤ U.re) (hV : 2 ≤ V.re) : ‖Gamma U * (Gamma (U + V))⁻¹‖ ≤ ‖(Gamma V)⁻¹‖ := by
  have h := Gamma_mul_Gamma_eq_betaIntegral (s := U) (t := V) (by linarith) (by linarith)
  have h1 : Gamma V ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have h2 : Gamma (U + V) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gamma U * (Gamma (U + V))⁻¹ = betaIntegral U V * (Gamma V)⁻¹ := by
    field_simp; rw [h]
  rw [h3, norm_mul]
  have := beta_le hU hV
  nlinarith [norm_nonneg (Gamma V)⁻¹]

theorem key (K : ℝ) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ u v : ℂ, |u.re| ≤ K → ‖v‖ ≤ K → 1 ≤ |u.im| →
    ‖Gamma u * (Gamma (u + v))⁻¹‖ ≤ C * |u.im| ^ N := by
  obtain ⟨m, hm⟩ := exists_nat_ge (K + 1)
  set n : ℕ := 2 * m + 1 with hn
  have hc : ContinuousOn (fun s : ℂ => (Gamma s)⁻¹) (Metric.closedBall 0 (K + n)) :=
    differentiable_one_div_Gamma.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) (K + n)).exists_bound_of_continuousOn hc
  refine ⟨|D| * (2 * |K| + n + 1) ^ n, n, by positivity, fun u v hu hv hi => ?_⟩
  have hK : 0 ≤ K := (norm_nonneg v).trans hv
  have hnm : (n : ℝ) = 2 * m + 1 := by rw [hn]; push_cast; ring
  set U : ℂ := u + m
  set V : ℂ := v + n - m
  have hUV : u + v + n = U + V := by simp only [U, V]; ring
  have hU : 1 ≤ U.re := by
    simp only [U, add_re, natCast_re]; linarith [(abs_le.1 hu).1]
  have hV : 2 ≤ V.re := by
    have : -K ≤ v.re := by linarith [(abs_le.1 ((abs_re_le_norm v).trans hv)).1]
    simp only [V, add_re, sub_re, natCast_re]; linarith
  have hVn : ‖V‖ ≤ K + n := by
    have e : V = v + ((m + 1 : ℕ) : ℂ) := by simp only [V]; rw [hn]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_natCast]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hDV : ‖(Gamma V)⁻¹‖ ≤ |D| := (hD V (by simpa using hVn)).trans (le_abs_self D)
  have hw : ‖u + v‖ + n ≤ (2 * |K| + n + 1) * |u.im| := by
    have h1 : ‖u + v‖ ≤ |u.re| + |u.im| + K := (norm_add_le _ _).trans (add_le_add (norm_le_abs_re_add_abs_im u) hv)
    rw [abs_of_nonneg hK]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  rw [norm_mul]
  calc ‖Gamma u‖ * ‖(Gamma (u + v))⁻¹‖ ≤ ‖Gamma U‖ * ((‖u + v‖ + n) ^ n * ‖(Gamma (u + v + n))⁻¹‖) :=
        mul_le_mul (up m u hi) (dn n (u + v)) (norm_nonneg _) (norm_nonneg _)
    _ = (‖u + v‖ + n) ^ n * ‖Gamma U * (Gamma (U + V))⁻¹‖ := by rw [hUV, norm_mul]; ring
    _ ≤ ((2 * |K| + n + 1) * |u.im|) ^ n * |D| :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hw _) ((quot hU hV).trans hDV) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end GeneralLinearForms.Proofs₂.GammaQuotientBound
