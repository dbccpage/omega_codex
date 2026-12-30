import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem intGL_one (V : B.HPlace ka K) : IsIntegralUnitDetAtPlace V (1 : Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨fun i j => ?_, by simp⟩
  rw [Matrix.one_apply]
  split_ifs
  · exact V.1.one_mem
  · exact V.1.zero_mem

theorem relTr_holds : RelTr := by
  intro l _ ka K _ _ _ d hpi
  constructor
  · intro b D ξ V
    refine ⟨1, ?_⟩
    have h : (d.pi V : K) ≠ 0 := Units.ne_zero _
    have key : ballTriangularMatrixInv d D (ξ + PadicSections.K.PrincipalRepartition ka b) V * !![1, b; 0, 1] * ballTriangularMatrix d D ξ V = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ballTriangularMatrix, ballTriangularMatrixInv, PadicSections.K.PrincipalRepartition, Matrix.mul_apply, Fin.sum_univ_two, zpow_neg] <;>
        field_simp <;> ring
    rw [key, Units.val_one, one_smul]
    exact intGL_one V
  · intro D ξ ξ' hξ V
    refine ⟨1, ?_⟩
    have h : (d.pi V : K) ≠ 0 := Units.ne_zero _
    have key : ballTriangularMatrixInv d D ξ' V * 1 * ballTriangularMatrix d D ξ V =
        !![1, (d.pi V : K) ^ (D V) * (ξ V - ξ' V); 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ballTriangularMatrix, ballTriangularMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, zpow_neg] <;>
        field_simp <;> ring
    rw [key, Units.val_one, one_smul]
    refine ⟨fun i j => ?_, by simp [Matrix.det_fin_two_of]⟩
    fin_cases i <;> fin_cases j
    · exact V.1.one_mem
    · show (d.pi V : K) ^ (D V) * (ξ V - ξ' V) ∈ V.1
      rw [← V.1.valuation_le_one_iff, map_mul, map_zpow₀]
      have hh := hξ V (d.pi V) (hpi V)
      simp only [Pi.sub_apply] at hh
      have hv : V.1.valuation (d.pi V : K) ≠ 0 := by simp [h]
      calc V.1.valuation (d.pi V : K) ^ (D V) * V.1.valuation (ξ V - ξ' V)
          ≤ V.1.valuation (d.pi V : K) ^ (D V) * V.1.valuation (d.pi V : K) ^ (-(D V)) :=
            mul_le_mul_right hh _
        _ = 1 := by rw [← zpow_add₀ hv, add_neg_cancel, zpow_zero]
    · exact V.1.zero_mem
    · exact V.1.one_mem

end FunctionFieldLFunctionRoots
end G
end PadicSections
