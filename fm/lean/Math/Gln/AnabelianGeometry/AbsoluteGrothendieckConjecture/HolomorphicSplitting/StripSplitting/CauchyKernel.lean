import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.IntermediateStatements

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
open MeasureTheory
noncomputable section

def kk (M : ℝ) (s : ℂ) : ℂ := (M : ℂ) / (s * (s + M))

theorem norm_cauchyKernel_le (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ρ ≤ ‖s‖ → ρ ≤ ‖s + M‖ →
    ‖kk M s‖ ≤ C * (1 + s.im ^ 2)⁻¹ := by
  have hm : 0 < min (ρ ^ 2) 1 := lt_min (by positivity) one_pos
  refine ⟨2 * M / min (ρ ^ 2) 1, by positivity, fun s h1 h2 => ?_⟩
  have a1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have a2 : |s.im| ≤ ‖s + M‖ := by simpa using Complex.abs_im_le_norm (s + M)
  have b1 : ρ ^ 2 ≤ ‖s‖ * ‖s + M‖ := by
    rw [sq]; exact mul_le_mul h1 h2 hρ.le (norm_nonneg _)
  have b2 : s.im ^ 2 ≤ ‖s‖ * ‖s + M‖ := by
    rw [← sq_abs, sq]; exact mul_le_mul a1 a2 (abs_nonneg _) (norm_nonneg _)
  have m1 : min (ρ ^ 2) 1 ≤ ρ ^ 2 := min_le_left _ _
  have m2 : min (ρ ^ 2) 1 ≤ 1 := min_le_right _ _
  have hp : 0 < ‖s‖ * ‖s + M‖ := lt_of_lt_of_le (by positivity) b1
  have hq : 0 < 1 + s.im ^ 2 := by positivity
  have key : min (ρ ^ 2) 1 * (1 + s.im ^ 2) ≤ 2 * (‖s‖ * ‖s + M‖) := by
    nlinarith [mul_le_mul_of_nonneg_right m2 (sq_nonneg s.im)]
  rw [kk, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ hp (mul_pos hm hq)]
  nlinarith [mul_le_mul_of_nonneg_left key hM.le]

theorem inv_one_add_sub_sq_le_peetre (y b : ℝ) : (1 + (y - b) ^ 2)⁻¹ ≤ (2 + 2 * b ^ 2) * (1 + y ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (y - 2 * b), mul_nonneg (sq_nonneg b) (sq_nonneg (y - b))]

theorem integrable_inv_one_add_sub_sq (b : ℝ) : Integrable fun y : ℝ => (1 + (y - b) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_sub_right b

theorem integral_inv_one_add_sub_sq (b : ℝ) : ∫ y : ℝ, (1 + (y - b) ^ 2)⁻¹ = Real.pi := by
  rw [integral_sub_right_eq_self (fun y : ℝ => (1 + y ^ 2)⁻¹) b, integral_univ_inv_one_add_sq]

theorem differentiableAt_cauchyKernel (M : ℝ) (s : ℂ) (h1 : s.re ≠ 0) (h2 : s.re + M ≠ 0) : DifferentiableAt ℂ (kk M) s := by
  have a1 : s ≠ 0 := fun h => h1 (by simp [h])
  have a2 : s + M ≠ 0 := fun h => h2 (by simpa using congrArg Complex.re h)
  unfold kk
  exact (differentiableAt_const _).div (by fun_prop) (mul_ne_zero a1 a2)

theorem norm_cauchyKernel_verticalLine_le (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : ℝ) (z : ℂ), ρ ≤ |x - z.re| →
    ρ ≤ x - z.re + M → ‖kk M (x + y * Complex.I - z)‖ ≤ C * (1 + (y - z.im) ^ 2)⁻¹ := by
  obtain ⟨C, hC, h⟩ := norm_cauchyKernel_le M ρ hM hρ
  refine ⟨C, hC, fun x y z h1 h2 => ?_⟩
  have := h (x + y * Complex.I - z) (h1.trans (by simpa using Complex.abs_re_le_norm (x + y * Complex.I - z)))
    (h2.trans (by simpa using Complex.re_le_norm (x + y * Complex.I - z + M)))
  simpa using this

theorem continuous_cauchyKernel_verticalLine (M x : ℝ) (z : ℂ) (h1 : x - z.re ≠ 0) (h2 : x - z.re + M ≠ 0) :
    Continuous fun y : ℝ => kk M (x + y * Complex.I - z) := by
  rw [continuous_iff_continuousAt]
  intro y
  have h := (differentiableAt_cauchyKernel M (x + y * Complex.I - z) (by simpa using h1) (by simpa using h2)).continuousAt
  exact ContinuousAt.comp (f := fun y : ℝ => (x : ℂ) + y * Complex.I - z) h (by fun_prop)

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
