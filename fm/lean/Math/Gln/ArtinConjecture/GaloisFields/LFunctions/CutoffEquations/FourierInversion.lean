import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
set_option autoImplicit false
open MeasureTheory Complex
open scoped FourierTransform ContDiff
noncomputable section
namespace ArtinGaloisProofs.FirstCutoffEquation

theorem hat_eq_fourierInv (η : ℝ → ℂ) (θ : ℝ) :
    (∫ ν : ℝ, η ν * exp (θ * I * ν)) = 𝓕⁻ η (θ / (2 * Real.pi)) := by
  rw [Real.fourierInv_eq']
  congr 1; ext v
  rw [smul_eq_mul, mul_comm]
  congr 1; congr 1
  have : (inner ℝ v (θ / (2 * Real.pi)) : ℝ) = v * (θ / (2 * Real.pi)) := by simp [mul_comm]
  rw [this]
  push_cast
  field_simp

theorem fourier_inv_pair (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (ν : ℝ) :
    𝓕 (𝓕⁻ η) ν = η ν := by
  have hi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hc
  have hF : Integrable (𝓕 η) := by
    have := (𝓕 (hc.toSchwartzMap hη)).integrable (μ := volume)
    exact this
  exact hi.fourier_fourierInv_eq hF hη.continuous.continuousAt

theorem hat_inversion (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (ν : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ : ℝ, exp (-(ν * (θ * I))) * ∫ x : ℝ, η x * exp (θ * I * x) = η ν := by
  simp_rw [hat_eq_fourierInv]
  set g : ℝ → ℂ := fun w => exp (↑(-2 * Real.pi * w * ν) * I) • 𝓕⁻ η w with hg
  have h1 : ∀ θ : ℝ, exp (-(ν * (θ * I))) * 𝓕⁻ η (θ / (2 * Real.pi)) = g (θ / (2 * Real.pi)) := by
    intro θ
    simp only [hg, smul_eq_mul]
    congr 2
    push_cast
    field_simp
  simp_rw [h1]
  rw [Measure.integral_comp_div g (2 * Real.pi), ← fourier_inv_pair η hη hc ν, Real.fourier_real_eq_integral_exp_smul]
  rw [abs_of_pos (by positivity), Complex.real_smul]
  push_cast
  field_simp
  simp only [hg]
  congr 1; ext v; congr 2; push_cast; ring

end ArtinGaloisProofs.FirstCutoffEquation
