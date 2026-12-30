import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.Equivariance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.PlaceBijection

noncomputable section

namespace PadicSections
namespace G

theorem layerPlaceIsRestriction_holds : LayerPlaceIsRestriction := by
  intro p l k L A _ _ _ _ _ hs H _ V
  exact layerPlaceBijection_surj hs.2.2.2.2.1 H V

theorem of_side (hS : LayerConstantsFunField) : LayerMapsEquivariant := layerMapsEquivariant_of_restriction hS layerPlaceIsRestriction_holds

end G
end PadicSections

end
