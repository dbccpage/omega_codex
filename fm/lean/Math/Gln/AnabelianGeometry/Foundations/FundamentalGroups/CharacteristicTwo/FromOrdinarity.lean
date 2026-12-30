import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.KummerRelationDivisors

namespace PadicSections
namespace G

theorem layerPrincipalMatchCharTwo_of_ordinarity (hF : LayersAreFunFields) (hBO : CharTwoOrdinarity) : LayerPrincipalMatchCharTwo :=
  layerPrincipalMatchCharTwo_of hF layerPlaceLiesUnder_holds inducedLayerPlaceBijection_holds (layerKummerRelProperties_of hF) hBO

end G
end PadicSections
