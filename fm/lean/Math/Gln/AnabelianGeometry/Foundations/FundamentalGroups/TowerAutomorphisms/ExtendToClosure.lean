import Mathlib

namespace PadicSections
namespace G

theorem exists_ringEquiv_extend_isAlgClosed {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] (T : IntermediateField L A) (ph : T ≃+* T) :
    ∃ ps : A ≃+* A, ∀ y : T, ps (y : A) = (ph y : A) := by
  haveI : Algebra.IsAlgebraic T A := Algebra.IsAlgebraic.tower_top (K := L) T
  haveI : IsAlgClosure T A := ⟨inferInstance, inferInstance⟩
  refine ⟨IsAlgClosure.equivOfEquiv A A ph, fun y => ?_⟩
  exact IsAlgClosure.equivOfEquiv_algebraMap A A ph y

end G
end PadicSections
