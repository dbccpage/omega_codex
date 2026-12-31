import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.Main

noncomputable section

namespace PadicSections
namespace G

open B

def GaloisLayerFiniteRamification : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsFunField k L → ∀ E : IntermediateField L A, FiniteDimensional L E →
      IsGalois L E → ∃ F : Set (HPlace k L), F.Finite ∧ twUnramOff k L A F E

end G
end PadicSections

end
