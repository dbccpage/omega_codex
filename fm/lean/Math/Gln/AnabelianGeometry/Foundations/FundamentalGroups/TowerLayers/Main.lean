import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.GoingDown

namespace PadicSections
namespace G

theorem twLayer : LayerTowerEqTower := proLTower_layer_of_up_of_down proLTower_going_up proLTower_going_down

end G
end PadicSections
