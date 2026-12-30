import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.GaloisLayerFinite

noncomputable section

namespace PadicSections
namespace G

open B

abbrev constantsImageSubfield (k L E : Type) [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E] :
    Subfield E :=
  ((algebraMap L E).comp (algebraMap k L)).fieldRange

def ConstantsImageCharP : Prop :=
  ∀ (p l : ℕ) (k L E : Type) [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E],
    p.Prime → l.Prime → l ≠ p → CharP k p →
      ringChar (constantsImageSubfield k L E) = p ∧ ((l : constantsImageSubfield k L E) ≠ 0)

def ConstantsImageAlgClosed : Prop :=
  ∀ (k L E : Type) [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E],
    IsAlgClosed k → IsAlgClosed (constantsImageSubfield k L E)

def FiniteExtFunFieldOverImage : Prop :=
  ∀ (k L E : Type) [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E],
    IsAlgClosed k → IsFunField k L → FiniteDimensional L E → IsFunField (constantsImageSubfield k L E) E

theorem layerConstantsFunField_of_constantsImage (hC : ConstantsImageCharP) (hA : ConstantsImageAlgClosed) (hF : FiniteExtFunFieldOverImage) : LayerConstantsFunField := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH
  obtain ⟨hk, hck, hfk, -, -, -⟩ := hs
  haveI : FiniteDimensional L (fixedLayer H) := finiteDimensional_towerLayerField_of_isOpen H hH
  obtain ⟨c1, c2⟩ := hC p l k L (fixedLayer H) hp hl hlp hck
  exact ⟨c1, c2, hA k L (fixedLayer H) hk, hF k L (fixedLayer H) hk hfk inferInstance⟩

end G
end PadicSections

end
