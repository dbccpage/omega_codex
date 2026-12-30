import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.LayerAssembly
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.CuspGenerator
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.FixedPlaceBelow
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.GenusAssembly

namespace PadicSections
namespace G

theorem cuspGroupLayerStablePlacesFinite_of_bijection (hRestrictionMapsStabilizers : StableRingGoodOnFiniteLayers) (hRes : FixedFieldResidueField)
    (hBr : LayerResidueFixedPlacesComparison) : CuspGroupLayerStablePlacesFinite :=
  cusp_fixed_places_layer_of_hurwitz hRestrictionMapsStabilizers (grdOne2T1Gen_of hRes) cusp_group_cyclic_on_layer
    restriction_to_normal_layer_fixes_place hBr

end G
end PadicSections
