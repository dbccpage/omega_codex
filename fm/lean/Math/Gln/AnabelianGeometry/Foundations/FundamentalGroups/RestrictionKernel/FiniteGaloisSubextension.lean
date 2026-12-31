import Mathlib

noncomputable section

namespace PadicSections
namespace G

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem exists_finite_galois_subextension_mem [IsGalois L K] (M : IntermediateField L K) [IsGalois L M] (x : K)
    (hx : x ∈ M) :
    ∃ N : IntermediateField L K, FiniteDimensional L N ∧ IsGalois L N ∧ x ∈ N ∧ N ≤ M := by
  let X : IntermediateField L K := IntermediateField.adjoin L {x}
  have hXf : FiniteDimensional L X :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have hNM : IntermediateField.normalClosure L X K ≤ M := by
    have : Normal L M := inferInstance
    refine (IntermediateField.normalClosure_le_iff_of_normal).2 ?_
    exact (IntermediateField.adjoin_simple_le_iff).2 hx
  exact ⟨_, normalClosure.is_finiteDimensional L X K, IsGalois.normalClosure L X K,
    IntermediateField.le_normalClosure X (IntermediateField.mem_adjoin_simple_self L x), hNM⟩

end G
end PadicSections

end
