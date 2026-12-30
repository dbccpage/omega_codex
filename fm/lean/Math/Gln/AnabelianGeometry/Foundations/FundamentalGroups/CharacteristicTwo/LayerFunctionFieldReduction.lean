import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.GaloisLayerFinite

noncomputable section

namespace PadicSections
namespace G

open B

def LayerConstantsAlgClosed : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    IsAlgClosed k → ∀ E : IntermediateField L (maximalProLExtension k L A l), IsAlgClosed (fullTowerLayerConstants E)

def LayerFunFieldOverImage : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    IsAlgClosed k → IsFunField k L → ∀ E : IntermediateField L (maximalProLExtension k L A l),
      FiniteDimensional L E → IsFunField (fullTowerLayerConstants E) E

theorem layersAreFunFields_fin {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (H : Subgroup (fullTowerGaloisGroup k L A l)) (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) :
    FiniteDimensional L (fixedLayer H) :=
  finiteDimensional_towerLayerField_of_isOpen (S := Set.univ) H hH

theorem layersAreFunFields_of (hA : LayerConstantsAlgClosed) (hF : LayerFunFieldOverImage) : LayersAreFunFields := by
  intro p l k L A _ _ _ _ _ _ _ _ hs H hH
  exact ⟨hA k L A l hs.1 _, hF k L A l hs.1 hs.2.2.1 _ (layersAreFunFields_fin H hH)⟩

end G
end PadicSections

end
