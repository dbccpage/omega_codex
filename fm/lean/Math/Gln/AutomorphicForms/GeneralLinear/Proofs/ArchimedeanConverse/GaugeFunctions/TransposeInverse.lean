import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.Dual
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.WhittakerNonvanishing
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SquareIntegral

open Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTypeTransposeInverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing (mul_scalarMatrix_comm_field)

variable {n : ℕ}

theorem transposeInv_mul₂ {R : Type} [CommRing R] (a b : GL (Fin n) R) : transposeInverse₃ (a * b) = transposeInverse₃ a * transposeInverse₃ b := by
  apply Units.ext
  show ((a * b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]

theorem transposeInv_scalar_eq_scalar_inv {R : Type} [CommRing R] (z : Rˣ) : transposeInverse₃ (blockScalarDiagonal n z : GL (Fin n) R) = blockScalarDiagonal n z⁻¹ := by
  apply Units.ext
  show (diagonal fun a : Fin n => if a.val < n then ((z⁻¹ : Rˣ) : R) else 1)ᵀ = diagonal fun a : Fin n => if a.val < n then ((z⁻¹ : Rˣ) : R) else 1
  rw [diagonal_transpose]

theorem main : ArchimedeanParameters.DualFactoredVectorExists → DualWhittakerType := by
  intro _ n c W
  refine ⟨fun h => GeneralLinearForms.Proofs₂.TransposeInverseDuality.wt_dual h, fun ⟨h, e, he⟩ => ⟨GeneralLinearForms.Proofs₂.TransposeInverseDuality.wt_dual h, e, fun z g => ?_⟩⟩
  show ‖W (wl n * transposeInverse₃ (blockScalarDiagonal n z * g))‖ ≤ _ * ‖W (wl n * transposeInverse₃ g)‖
  rw [transposeInv_mul₂, transposeInv_scalar_eq_scalar_inv, ← mul_assoc, mul_scalarMatrix_comm_field, mul_assoc]
  have := he z⁻¹ (wl n * transposeInverse₃ g)
  simpa [add_comm] using this

end GeneralLinearForms.Proofs₂.WhittakerTypeTransposeInverse
