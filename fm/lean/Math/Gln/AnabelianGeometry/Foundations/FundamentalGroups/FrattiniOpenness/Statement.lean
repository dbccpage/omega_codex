import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

namespace PadicSections
namespace G
namespace FrattiniOpenness

open B FrattiniFrame

def FrattiniSeriesIsOpen : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (p l : ℕ),
    IsAlgClosed k → CharP k p → p.Prime → l.Prime → l ≠ p → IsFunField k L → IsAlgClosed A →
    Algebra.IsAlgebraic L A → ∀ (T : Set (HPlace k L)), T.Finite → ∀ j,
      IsOpen (frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j : Set (towerGaloisGroup₂ k L A l T))

end FrattiniOpenness
end G
end PadicSections
