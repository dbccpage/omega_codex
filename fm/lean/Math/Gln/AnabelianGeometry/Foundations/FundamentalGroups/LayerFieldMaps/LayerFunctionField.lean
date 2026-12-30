import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.ConstantsCharacteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerConstantsFunField_holds : LayerConstantsFunField := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH
  obtain ⟨c1, c2⟩ := constantsImageCharP_holds p l k L (fixedLayer H) hp hl hlp hs.2.1
  obtain ⟨a1, f1⟩ := layersAreFunFields_holds p l k L A hp hl hlp hs H hH
  exact ⟨c1, c2, a1, f1⟩

end G
end PadicSections

end
