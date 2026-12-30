import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ExponentAdditivity

open NumberField RamanujanSelberg MeasureTheory Complex

namespace GeneralLinearForms.Proofs₂.SelfDualMeasureComplex
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

theorem sdR : IsSelfDualMeasure (volume : Measure ℝ) := by
  refine ⟨inferInstance, ?_⟩
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) (b := Real.pi) Real.pi_pos
  have hd : dd ℝ = 1 := by simp [dd]
  simp only [hd, Nat.cast_one, mul_one]
  rw [h]
  simp

theorem sdC : IsSelfDualMeasure ((2 : ENNReal) • (volume : Measure ℂ)) := by
  refine ⟨Measure.IsAddHaarMeasure.smul _ (by norm_num) (by norm_num), ?_⟩
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := 2 * Real.pi) (by positivity)
  have hd : dd ℂ = 2 := by simp [dd, Complex.finrank_real_complex]
  rw [integral_smul_measure]
  have e : (fun x : ℂ => Real.exp (-Real.pi * (dd ℂ : ℝ) * ‖x‖ ^ 2)) = fun x : ℂ => Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) := by
    funext x; rw [hd]; congr 1; push_cast; ring
  rw [e, h, Complex.finrank_real_complex]
  have : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp
  simp [this]

end GeneralLinearForms.Proofs₂.SelfDualMeasureComplex
