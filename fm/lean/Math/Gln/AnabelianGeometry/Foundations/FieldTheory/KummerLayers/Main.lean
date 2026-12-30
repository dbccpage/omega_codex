import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.FromParts
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

namespace PadicSections
namespace G

theorem towerKummer_of_layer_index (hLay : LayerTowerEqTower) (hIdx : KummerRamificationIndex) : TowerKummerTheory :=
  towerKummer_of_layer_unramified_index hLay towerUnramifiedOutside_holds hIdx

end G
end PadicSections
