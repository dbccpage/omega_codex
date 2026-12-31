import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open IntermediateField Polynomial

theorem exists_natDegree_bound_normalClosure (F E L : Type*) [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [FiniteDimensional F E] :
    ∃ D : ℕ, ∀ x : L, x ∈ normalClosure F E L → ∃ m : F[X], m ≠ 0 ∧ m.natDegree ≤ D ∧ aeval x m = 0 := by
  refine ⟨Module.finrank F (normalClosure F E L), fun x hx => ?_⟩
  let xN : normalClosure F E L := ⟨x, hx⟩
  have hint : IsIntegral F xN := .of_finite _ _
  refine ⟨minpoly F xN, minpoly.ne_zero hint, minpoly.natDegree_le xN, ?_⟩
  have h : aeval (xN : L) (minpoly F xN) = 0 := by
    rw [← IntermediateField.algebraMap_apply, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  exact h

end KummerReductionSourceData
end G
end PadicSections
