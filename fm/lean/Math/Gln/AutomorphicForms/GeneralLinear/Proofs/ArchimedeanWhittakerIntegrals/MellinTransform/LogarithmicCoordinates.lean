import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex MeasureTheory Set
open scoped Topology FourierTransform Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform

def RealLineFourierIntegral (g : ℝ → ℂ) (u : ℝ) : ℂ := ∫ y : ℝ, g y * exp (y * I * u)

theorem norm_exp_ofReal_mul_I_mul (y u : ℝ) : ‖exp ((y : ℂ) * I * u)‖ = 1 := by
  have : (y : ℂ) * I * u = ((y * u : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

theorem continuous_HH_of_integrable (g : ℝ → ℂ) (hc : Continuous g) (hi : Integrable g) : Continuous (RealLineFourierIntegral g) := by
  unfold RealLineFourierIntegral
  apply continuous_of_dominated (bound := fun y => ‖g y‖)
  · intro u
    exact (hc.mul (by fun_prop)).aestronglyMeasurable
  · intro u
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul, norm_exp_ofReal_mul_I_mul, mul_one]
  · exact hi.norm
  · refine Eventually.of_forall fun y => ?_
    fun_prop

theorem four (g : ℝ → ℂ) (w : ℝ) : 𝓕 g w = RealLineFourierIntegral g (-(2 * π * w)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, RealLineFourierIntegral]
  congr 1; ext y
  rw [smul_eq_mul, mul_comm]
  congr 2; push_cast; ring

theorem upper_bound₂ (u : ℝ) : Real.exp (-|u|) ≤ 2 * (1 + u ^ 2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg u)
  rw [Real.exp_neg, sq_abs] at *
  have h1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) h1]
  nlinarith [abs_nonneg u]

theorem integrable_HH_of_norm_le_exp_neg_abs (g : ℝ → ℂ) (hc : Continuous g) (hi : Integrable g) (C : ℝ)
    (hb : ∀ u, ‖RealLineFourierIntegral g u‖ ≤ C * Real.exp (-|u|)) : Integrable (RealLineFourierIntegral g) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  refine Integrable.mono' (g := fun u => C * (2 * (1 + u ^ 2)⁻¹)) ?_ (continuous_HH_of_integrable g hc hi).aestronglyMeasurable ?_
  · exact (integrable_inv_one_add_sq.const_mul 2).const_mul C
  · exact Eventually.of_forall fun u => (hb u).trans (mul_le_mul_of_nonneg_left (upper_bound₂ u) hC)

theorem inv (g : ℝ → ℂ) (hc : Continuous g) (hi : Integrable g) (C : ℝ)
    (hb : ∀ u, ‖RealLineFourierIntegral g u‖ ≤ C * Real.exp (-|u|)) (τ : ℝ) :
    ∫ u : ℝ, RealLineFourierIntegral g u * exp (-(τ * I * u)) = 2 * π * g τ := by
  have hH := integrable_HH_of_norm_le_exp_neg_abs g hc hi C hb
  have hF : 𝓕 g = fun w => RealLineFourierIntegral g ((-(2 * π)) * w) := by
    ext w; rw [four]; congr 1; ring
  have hFi : Integrable (𝓕 g) := by
    rw [hF]; exact hH.comp_mul_left' (by simp [Real.pi_ne_zero])
  have h := congrFun (hc.fourierInv_fourier_eq hi hFi) τ
  rw [Real.fourierInv_eq'] at h
  have h2 := Measure.integral_comp_mul_left (fun u : ℝ => RealLineFourierIntegral g u * exp (-(τ * I * u))) (-(2 * π))
  have h3 : (∫ x : ℝ, RealLineFourierIntegral g (-(2 * π) * x) * exp (-(τ * I * ((-(2 * π) * x : ℝ) : ℂ)))) = g τ := by
    rw [← h]
    congr 1; ext v
    rw [hF, smul_eq_mul, mul_comm]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [h3] at h2
  have hp : |(-(2 * π))⁻¹| = (2 * π)⁻¹ := by
    rw [abs_inv, abs_neg, abs_of_pos (by positivity)]
  rw [hp] at h2
  rw [h2, real_smul]
  push_cast
  field_simp

theorem cov (F : ℝ → ℂ) : ∫ r in Ioi (0 : ℝ), F r / r = ∫ u : ℝ, F (Real.exp u) := by
  have h := mellin_eq_fourier F (s := 0)
  rw [Real.fourier_real_eq_integral_exp_smul, mellin] at h
  simp only [zero_re, neg_zero, zero_mul, Real.exp_zero, one_smul, zero_im, zero_div, mul_zero, ofReal_zero,
    Complex.exp_zero, zero_sub, smul_eq_mul, one_mul] at h
  rw [← integral_neg_eq_self (fun u => F (Real.exp u)), ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [cpow_neg_one]
  rw [div_eq_mul_inv, mul_comm]

end GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform
