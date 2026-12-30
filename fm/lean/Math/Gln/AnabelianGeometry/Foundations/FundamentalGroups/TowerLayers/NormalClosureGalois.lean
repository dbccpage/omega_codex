import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem finite_isGalois_normalClosure {L A : Type} [Field L] [Field A] [Algebra L A] [Normal L A]
    (N : IntermediateField L A) [FiniteDimensional L N] [Algebra.IsSeparable L N] :
    FiniteDimensional L (IntermediateField.normalClosure L N A) ∧
      IsGalois L (IntermediateField.normalClosure L N A) := by
  have h1 : N ≤ separableClosure L A := fun x hx =>
    (mem_separableClosure_iff).2 (IntermediateField.isSeparable_of_mem_isSeparable L A hx)
  have h2 : IntermediateField.normalClosure L N A ≤ separableClosure L A := by
    have := IntermediateField.normalClosure_mono N (separableClosure L A) h1
    rwa [separableClosure.normalClosure_eq_self] at this
  have : Algebra.IsSeparable L (IntermediateField.normalClosure L N A) :=
    Algebra.IsSeparable.of_algHom _ _ (IntermediateField.inclusion h2)
  exact ⟨inferInstance, isGalois_iff.mpr ⟨inferInstance, inferInstance⟩⟩

end G
end PadicSections

end
