import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SelfDualMeasures

open MeasureTheory Complex

namespace GeneralLinearForms.Proofs₂.SelfDualMeasureExistence
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

theorem main : St_sd := by
  refine ⟨⟨volume, inferInstance, ?_⟩, ⟨(2 : ENNReal) • volume, ?_, ?_⟩⟩
  · have d1 : dd ℝ = 1 := Module.finrank_self ℝ
    rw [d1]
    have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) (b := Real.pi) Real.pi_pos
    simp only [Nat.cast_one, mul_one]
    rw [this, div_self Real.pi_ne_zero, Real.one_rpow]
  · exact Measure.IsAddHaarMeasure.smul _ (by norm_num) (by norm_num)
  · have d2 : dd ℂ = 2 := Complex.finrank_real_complex
    rw [d2, integral_smul_measure]
    have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := Real.pi * 2) (by positivity)
    have e : (fun x : ℂ => Real.exp (-Real.pi * ((2 : ℕ) : ℝ) * ‖x‖ ^ 2)) = fun x : ℂ => Real.exp (-(Real.pi * 2) * ‖x‖ ^ 2) := by
      funext x; congr 1; push_cast; ring
    rw [e, this, Complex.finrank_real_complex]
    have : (Real.pi / (Real.pi * 2)) = 1 / 2 := by field_simp
    rw [this]; norm_num

end GeneralLinearForms.Proofs₂.SelfDualMeasureExistence
