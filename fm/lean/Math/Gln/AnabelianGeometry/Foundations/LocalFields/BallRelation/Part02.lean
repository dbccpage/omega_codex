import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem relDiag_holds : RelDiag := by
  intro l _ ka K _ _ _ d hpi a δ Da ha hδ hDa D ξ V
  refine ⟨(Units.mk0 δ hδ)⁻¹, ?_⟩
  have h : (d.pi V : K) ≠ 0 := Units.ne_zero _
  have key : (((Units.mk0 δ hδ)⁻¹ : Kˣ) : K) •
      (ballTriangularMatrixInv d (D - Da) ((a / δ) • ξ) V * !![a, 0; 0, δ] * ballTriangularMatrix d D ξ V) =
        !![(a / δ) * (d.pi V : K) ^ (-(Da V)), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ballTriangularMatrix, ballTriangularMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, zpow_neg, zpow_sub₀ h] <;>
      (try field_simp) <;> (try ring_nf) <;> (try simp)
  rw [key]
  have hv : V.1.valuation (d.pi V : K) ≠ 0 := by simp [h]
  have hu : V.1.valuation ((a / δ) * (d.pi V : K) ^ (-(Da V))) = 1 := by
    rw [map_mul, map_zpow₀, hDa V (d.pi V) (hpi V), ← zpow_add₀ hv, add_neg_cancel, zpow_zero]
  refine ⟨fun i j => ?_, by simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]; exact hu⟩
  fin_cases i <;> fin_cases j
  · show (a / δ) * (d.pi V : K) ^ (-(Da V)) ∈ V.1
    rw [← V.1.valuation_le_one_iff, hu]
  · exact V.1.zero_mem
  · exact V.1.zero_mem
  · exact V.1.one_mem

end FunctionFieldLFunctionRoots
end G
end PadicSections
