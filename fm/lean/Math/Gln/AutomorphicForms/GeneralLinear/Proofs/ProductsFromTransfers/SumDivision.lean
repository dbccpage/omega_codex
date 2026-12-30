import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SelfDualMeasure

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

namespace GeneralLinearForms.Proofs₂.LebesgueMeasureSelfDuality
open GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

theorem main : GeneralLinearForms.ProductsFromTransfers.LebesgueMeasureSelfDual := by
  refine ⟨inferInstance, ?_⟩
  have hd : dd ℝ = 1 := by simp [dd]
  have h := integral_gaussian Real.pi
  rw [div_self Real.pi_ne_zero, Real.sqrt_one] at h
  rw [← h]
  congr 1
  ext x
  simp [hd]

end GeneralLinearForms.Proofs₂.LebesgueMeasureSelfDuality
