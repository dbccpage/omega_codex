import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Continuity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Kernel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main

noncomputable section

namespace PadicSections
namespace G

theorem restriction_to_unramified_tower : RestrictionToUnramifiedTower := by
  intro k L A _ _ _ _ _ l S hB H hH
  letI := layerConstantAlgebra H
  letI := layerAmbientAlgebra H
  have hL : layerTowerEq H := twLayer k L A l S hB H hH
  have hb := twBase_towerLayerField hB H hH
  refine ⟨hb.2.1, hb.2.2.2.1, fun y hy => (hL y).1 (unramifiedTower_le_layerTower H hy), restrictToUnramifiedTower H hL,
    continuous_restrictToUnramifiedTower H hL, restrictToUnramifiedTower_surj H hL hH, fun g y h₁ h₂ => restrictToUnramifiedTower_coe H hL g y h₁ h₂,
    fun g => restrictToUnramifiedTower_eq_one_iff H hB hH hL g⟩

end G
end PadicSections

end
