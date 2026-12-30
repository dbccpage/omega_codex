import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.HigherLayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.FiniteExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.KummerOrdersReduction

noncomputable section

namespace PadicSections
namespace G

open B

theorem finiteExtIsFunField_holds : FiniteExtIsFunField := by
  intro K F E _ _ _ _ _ _ _ hK hF hE
  exact isFunField_of_finiteDimensional₃ hF

theorem upperLayerFunField_holds : UpperLayerFunField :=
  upperLayerFunField_of layerConstantsFunField_holds finiteExtIsFunField_holds

theorem kummerPartnerOrderCoprime_holds : KummerPartnerOrderCoprime :=
  kummerPartnerOrderCoprime_of layerConstantsFunField_holds

end G
end PadicSections

end
