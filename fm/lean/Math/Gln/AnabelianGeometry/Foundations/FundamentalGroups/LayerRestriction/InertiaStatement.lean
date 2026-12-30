import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Transport

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra


def inertiaLayerCorrespondence : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    ∀ (hL : layerTowerEq H) (g : H),
      (∃ I ∈ towerInertiaGroupsOverSet l S, (g : towerGaloisGroup₂ k L A l S) ∈ I) ↔
        ∃ W' : towerPlace k (towerLayerField H) A l (layerPlaces₂ H),
          (∃ V ∈ layerPlaces₂ H \ ∅, W'.1.comap (algebraMap (towerLayerField H) _) = V.1) ∧
          layerTowerAction H hL g ∈ twStab W'

end G
end PadicSections

end
