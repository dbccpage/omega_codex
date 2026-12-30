import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.StripSplitting.CauchyKernel

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
open MeasureTheory
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def TT (M x : ℝ) (f : ℂ → E) (z : ℂ) : E := ∫ y : ℝ, kk M (x + y * Complex.I - z) • f (x + y * Complex.I)

theorem integrable_kk_smul_vertical (M x B : ℝ) (hM : 0 < M) (g : ℝ → E) (hc : Continuous g) (hb : ∀ y : ℝ, ‖g y‖ ≤ B) (z : ℂ)
    (h1 : x - z.re ≠ 0) (h2 : 0 < x - z.re + M) :
    Integrable fun y : ℝ => kk M (x + y * Complex.I - z) • g y := by
  obtain ⟨C, hC, h⟩ := norm_cauchyKernel_verticalLine_le M (min |x - z.re| (x - z.re + M)) hM (lt_min (abs_pos.2 h1) h2)
  refine Integrable.mono' (((integrable_inv_one_add_sub_sq z.im).const_mul C).mul_const B)
    ((continuous_cauchyKernel_verticalLine M x z h1 h2.ne').smul hc).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul (h x y z (min_le_left _ _) (min_le_right _ _)) (hb y) (norm_nonneg _) (by positivity)

theorem norm_lineTransform_le (M ρ B : ℝ) (hM : 0 < M) (hρ : 0 < ρ) : ∃ K : ℝ, ∀ (x : ℝ) (f : ℂ → E) (z : ℂ),
    (∀ y : ℝ, ‖f (x + y * Complex.I)‖ ≤ B) → ρ ≤ |x - z.re| → ρ ≤ x - z.re + M → ‖TT M x f z‖ ≤ K := by
  obtain ⟨C, hC, h⟩ := norm_cauchyKernel_verticalLine_le M ρ hM hρ
  refine ⟨C * Real.pi * B, fun x f z hb h1 h2 => ?_⟩
  have := norm_integral_le_of_norm_le (f := fun y : ℝ => kk M (x + y * Complex.I - z) • f (x + y * Complex.I))
    (((integrable_inv_one_add_sub_sq z.im).const_mul C).mul_const B) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul]
      exact mul_le_mul (h x y z h1 h2) (hb y) (norm_nonneg _) (by positivity))
  rwa [integral_mul_const, integral_const_mul, integral_inv_one_add_sub_sq] at this

theorem differentiableOn_lineTransform (hP : Par_Cut) (M x B : ℝ) (hM : 0 < M) (f : ℂ → E)
    (hc : Continuous fun y : ℝ => f (x + y * Complex.I)) (hb : ∀ y : ℝ, ‖f (x + y * Complex.I)‖ ≤ B)
    (U : Set ℂ) (hU : IsOpen U) (h : ∀ z ∈ U, x - z.re ≠ 0 ∧ 0 < x - z.re + M) :
    DifferentiableOn ℂ (TT M x f) U := by
  refine hP E U (fun (z : ℂ) (y : ℝ) => kk M (x + y * Complex.I - z) • f (x + y * Complex.I)) hU ?_ ?_ ?_
  · intro y z hz
    have h1 := differentiableAt_cauchyKernel M (x + y * Complex.I - z) (by simpa using (h z hz).1) (by simpa using (h z hz).2.ne')
    have h2 : DifferentiableAt ℂ (fun w : ℂ => kk M (x + y * Complex.I - w)) z :=
      DifferentiableAt.comp (f := fun w : ℂ => (x : ℂ) + y * Complex.I - w) z h1 (by fun_prop)
    exact (h2.smul_const _).differentiableWithinAt
  · intro z hz
    exact (continuous_cauchyKernel_verticalLine M x z (h z hz).1 (h z hz).2.ne').smul hc
  · intro z0 hz
    obtain ⟨h1, h2⟩ := h z0 hz
    obtain ⟨ρ, hρ, r1, r2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ |x - z0.re| ∧ 2 * ρ ≤ x - z0.re + M :=
      ⟨min |x - z0.re| (x - z0.re + M) / 2, half_pos (lt_min (abs_pos.2 h1) h2),
        by linarith [min_le_left |x - z0.re| (x - z0.re + M)],
        by linarith [min_le_right |x - z0.re| (x - z0.re + M)]⟩
    obtain ⟨C, hC, hk⟩ := norm_cauchyKernel_verticalLine_le M ρ hM hρ
    refine ⟨ρ, fun y : ℝ => C * ((2 + 2 * ρ ^ 2) * (1 + (y - z0.im) ^ 2)⁻¹) * B, hρ,
      (((integrable_inv_one_add_sub_sq z0.im).const_mul _).const_mul C).mul_const B, fun z hz y => ?_⟩
    have d : ‖z - z0‖ < ρ := by simpa [dist_eq_norm] using hz
    have d1 : |z.re - z0.re| < ρ := lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - z0)) d
    have d2 : |z.im - z0.im| < ρ := lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - z0)) d
    have e1 : ρ ≤ |x - z.re| := by
      have := abs_sub_le x z.re z0.re
      linarith
    have e2 : ρ ≤ x - z.re + M := by linarith [(abs_lt.1 d1).2]
    have p := inv_one_add_sub_sq_le_peetre (y - z0.im) (z.im - z0.im)
    rw [show y - z0.im - (z.im - z0.im) = y - z.im by ring] at p
    have q : (z.im - z0.im) ^ 2 ≤ ρ ^ 2 := sq_le_sq' (abs_lt.1 d2).1.le (abs_lt.1 d2).2.le
    have p2 : (1 + (y - z.im) ^ 2)⁻¹ ≤ (2 + 2 * ρ ^ 2) * (1 + (y - z0.im) ^ 2)⁻¹ :=
      p.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [norm_smul]
    exact mul_le_mul ((hk x y z e1 e2).trans (mul_le_mul_of_nonneg_left p2 hC)) (hb y) (norm_nonneg _)
      (by positivity)

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
