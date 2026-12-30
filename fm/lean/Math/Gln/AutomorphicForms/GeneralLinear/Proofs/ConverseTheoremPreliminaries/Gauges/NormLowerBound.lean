import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanNormLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem one_le_matrixNorm (y : GL (Fin (m + 1)) (EE k)) : 1 ≤ nm y := by
  have h1 : (1 : ℝ) ≤ ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ := one_le_norm_one _
  have h2 : ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ ≤ ‖y.val‖ * ‖y.inv‖ := by
    rw [← y.val_inv]; exact norm_mul_le _ _
  have ha := norm_nonneg y.val
  have hb := norm_nonneg y.inv
  unfold nm
  by_contra hlt
  push Not at hlt
  nlinarith

end GeneralLinearForms.Proofs₂.ArchimedeanNormLowerBound
