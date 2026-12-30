import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.Restriction

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def valuationSubringTrace {E E' : IntermediateField L A} (h : E ≤ E') (W : ValuationSubring E') :
    ValuationSubring E :=
  W.comap (IntermediateField.inclusion h).toRingHom

theorem valuationSubringTrace_mem {E E' : IntermediateField L A} (h : E ≤ E') (W : ValuationSubring E')
    (y : E) : y ∈ valuationSubringTrace h W ↔ IntermediateField.inclusion h y ∈ W := Iff.rfl

theorem valuationSubringTrace_L {E E' : IntermediateField L A} (h : E ≤ E') (W : ValuationSubring E') :
    (valuationSubringTrace h W).comap (algebraMap L E) = W.comap (algebraMap L E') := by
  ext x; rfl

theorem valuationSubringTrace_alg {E E' : IntermediateField L A} (h : E ≤ E') (x : L) :
    IntermediateField.inclusion h (algebraMap L E x) = algebraMap L E' x := rfl

theorem valuationSubringTrace_stab {E E' : IntermediateField L A} (h : E ≤ E') [Normal L E]
    (W : ValuationSubring E') (σ : E' ≃ₐ[L] E') (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) :
    ∀ a, restrictNormalOfLE h σ a ∈ valuationSubringTrace h W ↔ a ∈ valuationSubringTrace h W := by
  intro a
  rw [valuationSubringTrace_mem, valuationSubringTrace_mem]
  have : IntermediateField.inclusion h (restrictNormalOfLE h σ a) =
      σ (IntermediateField.inclusion h a) := Subtype.ext (restrictNormalOfLE_spec h σ a)
  rw [this]
  exact hσ _

end G
end PadicSections

end
