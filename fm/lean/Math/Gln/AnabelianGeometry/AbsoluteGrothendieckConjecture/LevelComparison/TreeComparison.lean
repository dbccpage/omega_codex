import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.TowerComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Comparison

namespace AbsoluteGrothendieck.LevelTreeComparison
variable (p : ℕ) [Fact p.Prime]

theorem towerComparison_holds : TowerComparison p := TowerComparison₂.towerComparison_of_levelKernelGroups p (Tw.tw_Tr p) (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p) (ProPCurveIsomorphisms.place_stabilisers_holds p) (maximalProPQuotient_holds p) (levelTrees_holds p)
  (oneCuspOpenSubgroup_holds p) (levelKernelGroupsProperty_holds p) (invertedEdgeVanishes_holds p) (levelTreeComparison_Fld p) (levelTreeComparison_Eq p) (levelTreeComparison_Id p)
theorem treeComparison_KC_holds : VertexOverVertexKernelGroups p := TowerComparison₂.kernelComparison_of_towerComparison p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (twistedConjugationAction_holds₂ p) (levelTreeComparison_Id p) (towerComparison_holds p)
theorem treeComparison_holds : TreeComparison p := ComparisonFromParts.as_cmp p (invertedEdgeVanishes_holds p) (levelTreeComparison_Id p) (treeComparison_KC_holds p) (chainsModProPResidual_holds p)

end AbsoluteGrothendieck.LevelTreeComparison
