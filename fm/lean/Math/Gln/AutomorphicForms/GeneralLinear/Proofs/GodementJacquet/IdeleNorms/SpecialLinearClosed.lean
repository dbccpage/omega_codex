import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.InvertibleMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.DeterminantScaling
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicIntegration.ProductMeasures

open Matrix MeasureTheory Set Topology
open scoped Classical ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.SpecialLinearClosed
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {K : Type} [NormedField K] {n : ℕ}

theorem det_cont : Continuous (GeneralLinearGroup.det : GL (Fin n) K →* Kˣ) := by
  rw [Units.continuous_iff]
  exact ⟨Units.continuous_val.matrix_det, (Units.continuous_val.comp continuous_inv).matrix_det⟩

theorem sl_closed : IsClosed (((GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker : Subgroup _) : Set (GL (Fin n) K)) :=
  isClosed_singleton.preimage det_cont

end GeneralLinearForms.GodementJacquet.SpecialLinearClosed
