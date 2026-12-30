import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.Characteristic

noncomputable section

namespace PadicSections
namespace G

theorem layer_cover_facts_of_pic_and_genus_change (hPic : PicHypConstantsChange) (hG : GenusConstantsChange) :
    LayerFieldHypotheses ∧ LayerConstantsSurjective ∧ TowerHasPrimePowerRoots ∧ PartnerLayerGenusEq ∧ LayerPlaceBijectionOverConstants :=
  layer_cover_facts_of_constants_change functionFieldConstantsChange_holds hPic hG algClosedConstantsChange_holds extensionSameCharacteristic_holds

end G
end PadicSections

end
