import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.PieriDeterminant

open Matrix Finset

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PieriRecursionSolution
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.PieriBound

theorem main : PieriRecursionHasSolution := by
  intro n a hc hne
  obtain ⟨z, hz⟩ := ex_z a hc
  have hprod : a.prod = ∏ j, z j := by rw [hz]; rfl
  have hP : ∏ j, z j ≠ 0 := hprod ▸ hne
  have hdet : IsUnit (UpperBidiagonalMatrix z) := by rw [Matrix.isUnit_iff_isUnit_det, det_Cm]; exact hP.isUnit
  have hU : ((hdet.unit : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = UpperBidiagonalMatrix z := hdet.unit_spec
  have h0a : Antitone (0 : Fin n → ℤ) := fun _ _ _ => le_rfl
  refine ⟨DominantDeterminant hdet.unit, pieri_Dp a z hz hc hne _ hU, ?_⟩
  simp only [DominantDeterminant, if_pos h0a, M_zero _ z hU]

end GeneralLinearForms.GodementJacquet.PieriRecursionSolution
