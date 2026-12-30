import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Roots
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Surjective
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Order

namespace PadicSections
namespace G

theorem towerKummer_of_layer_unramified_index (hLay : LayerTowerEqTower) (hUnr : TowerUnramifiedOutside) (hIdx : KummerRamificationIndex) :
    TowerKummerTheory :=
  towerKummer_of_roots_surjective_order (kummerRootsInTower_of_layer hLay) (kummerCharacterSurjective_of_layer_of_unramified hLay hUnr) (kummerCharacterAtPlaceEqOrder_of_roots_of_index (kummerRootsInTower_of_layer hLay) hIdx)

end G
end PadicSections
