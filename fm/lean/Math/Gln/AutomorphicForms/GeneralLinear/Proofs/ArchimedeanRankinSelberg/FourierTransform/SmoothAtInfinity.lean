import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FourierTransform.DerivativeIntegral

open Filter Complex MeasureTheory
open scoped Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierTransformSmoothAtInfinity

theorem main : GeneralLinearForms.ArchimedeanRankinSelberg.FourierBoundOfInversionForm := by
  intro k η hk hη
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨K, hK⟩ := red m
  set θ := min η 1 with hθd
  have hθ : 0 < θ := lt_min hη one_pos
  have hθ1 : θ ≤ 1 := min_le_right _ _
  set Iθ := ∫ y : ℝ, (1 + |y|) ^ (-(1 + θ)) with hI
  have hI0 : 0 ≤ Iθ := integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
  have hp := Real.pi_pos
  refine ⟨(2 * Real.pi) ^ m * (4 * (1 + |K|) * (2 * Real.pi) * Iθ), fun φ h A hφ hh he hA => ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by omega) 0 (by simp)).1
  obtain ⟨φ₀, H, a1, a2, a3, a4, a5, a6⟩ := hK φ h A A hφ hh (fun y hy => by simpa using he y hy)
    (fun x hx => by simpa [iteratedDeriv_one] using (hA 1 (by omega) x hx).1) (fun j hj x hx => (hA j (by omega) x hx).2)
  have a3' : ∀ y : ℝ, 1 < |y| → φ₀ y = H y⁻¹ := fun y hy => a3 y hy.le
  have hint : ∀ n, Integrable (iteratedDeriv n (deriv φ₀)) := fun n => by
    rw [← iteratedDeriv_succ']
    obtain ⟨B, hB⟩ := norm_iteratedDeriv_succ_le_inv_sq a2 a3' n
    exact integ (a1.continuous_iteratedDeriv _ (by exact_mod_cast le_top)) hB
  have hkk : iteratedDeriv (m + 1) φ = iteratedDeriv m (deriv φ₀) := by rw [← a4, iteratedDeriv_succ']
  rw [hkk]
  refine ⟨hint m, fun τ hτ => ?_⟩
  have hK0 : 0 ≤ |K| * A := mul_nonneg (abs_nonneg _) hA0
  have hD0 : 0 ≤ (1 + |K|) * A := by positivity
  have hgb : ∀ y, ‖deriv φ₀ y‖ ≤ 4 * ((1 + |K|) * A) * ((1 + |y|) ^ 2)⁻¹ := wt hD0
    (fun y hy => (a5 y hy).trans (by nlinarith [le_abs_self K]))
    (fun y hy => by
      have hy1 : |y⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hy.le
      rw [dinv (differentiable_of_smooth a2) a3' y hy, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((a6 _ hy1).trans (by nlinarith)) (sq_nonneg _))
  have h0 := integral_deriv_eq_zero_of_eq_comp_inv a1 a2 a3 (by simpa using hint 0)
  have hf := fin (smooth_deriv₂ a1).continuous (by positivity) hgb h0 θ hθ hθ1 τ
  rw [four, Real.fourier_iteratedDeriv (N := ⊤) (smooth_deriv₂ a1) (fun n _ => hint n) le_top]
  show ‖(2 * Real.pi * I * τ) ^ m • 𝓕 (deriv φ₀) τ‖ ≤ _
  rw [← four, norm_smul, norm_pow, show ‖(2 * Real.pi * I * τ : ℂ)‖ = 2 * Real.pi * |τ| by
    simp [abs_of_pos hp]]
  by_cases ht : τ = 0
  · subst ht
    have : ∫ y : ℝ, deriv φ₀ y * exp (-(2 * Real.pi * I * ((0 : ℝ) : ℂ) * y)) = 0 := by simpa using h0
    rw [this, norm_zero, mul_zero]
    have := Real.rpow_nonneg (abs_nonneg (0 : ℝ)) (((m + 1 : ℕ) : ℝ) - η)
    positivity
  · have ht0 : 0 < |τ| := abs_pos.2 ht
    have e1 : |τ| ^ m * |τ| ^ (1 - θ) ≤ |τ| ^ (((m + 1 : ℕ) : ℝ) - η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
      refine Real.rpow_le_rpow_of_exponent_ge ht0 hτ ?_
      push_cast; linarith [min_le_left η 1]
    calc (2 * Real.pi * |τ|) ^ m * ‖∫ y : ℝ, deriv φ₀ y * exp (-(2 * Real.pi * I * τ * y))‖
        ≤ (2 * Real.pi * |τ|) ^ m * (4 * ((1 + |K|) * A) * (2 * Real.pi) * Iθ * |τ| ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (2 * Real.pi) ^ m * (4 * (1 + |K|) * (2 * Real.pi) * Iθ) * A * (|τ| ^ m * |τ| ^ (1 - θ)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)

end GeneralLinearForms.Proofs₂.FourierTransformSmoothAtInfinity
