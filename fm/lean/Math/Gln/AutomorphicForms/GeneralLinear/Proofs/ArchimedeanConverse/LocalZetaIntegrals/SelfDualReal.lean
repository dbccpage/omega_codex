import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WeakProductsAndTheta

open NumberField RamanujanSelberg MeasureTheory Complex

namespace GeneralLinearForms.Proofs₂.SelfDualMeasureReal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

theorem sdR : IsSelfDualMeasure (volume : Measure ℝ) := by
  refine ⟨inferInstance, ?_⟩
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) (b := Real.pi) Real.pi_pos
  have hd : dd ℝ = 1 := by simp [dd]
  simp only [hd, Nat.cast_one, mul_one]
  rw [h]
  simp

end GeneralLinearForms.Proofs₂.SelfDualMeasureReal
