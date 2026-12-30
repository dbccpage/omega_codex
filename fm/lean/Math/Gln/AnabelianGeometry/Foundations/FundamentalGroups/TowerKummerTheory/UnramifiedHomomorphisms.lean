import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.HomomorphismCount

noncomputable section

namespace PadicSections
namespace G

theorem unramifiedHomZMod_holds : UnramifiedHomCountInvariant := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l S S' Q ph ps al hM H _
  exact card_openKerHomTrivialOn_map l (towerInertiaGroupsOverSet l S) (towerInertiaGroupsOverSet l S') al hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H

end G
end PadicSections

end
