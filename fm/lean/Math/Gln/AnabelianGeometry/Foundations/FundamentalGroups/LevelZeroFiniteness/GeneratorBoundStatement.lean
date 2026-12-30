import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.BoundStatements

noncomputable section

namespace PadicSections
namespace G
namespace GeneratorCountBound

open B FrattiniFrame FrattiniQuotientBounds

def TopologicalGeneratorBound : Prop :=
  ∀ p g l t : ℕ, ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (T : Set (HPlace k L)), BdHyp k L A p g l t T →
      ∃ x : Fin (2 * g + t) → towerGaloisGroup₂ k L A l T,
        Dense ((Subgroup.closure (Set.range x) : Subgroup (towerGaloisGroup₂ k L A l T)) :
          Set (towerGaloisGroup₂ k L A l T))

end GeneratorCountBound
end G
end PadicSections
