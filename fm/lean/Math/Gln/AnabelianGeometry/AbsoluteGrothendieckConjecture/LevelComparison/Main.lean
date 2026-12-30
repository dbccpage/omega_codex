import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.KernelGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.SingleLevelTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.UpperBoundTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.LowerBoundTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.VanishingFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.EqualityCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.GraphProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.BivalentContraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.FixingTwoVertices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.LargerVertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.TowerGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.StabiliserImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.ImageGraphConstruction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Unramified.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Unramified.RiemannHurwitz

namespace AbsoluteGrothendieck.LevelTreeComparison
variable (p : ℕ) [Fact p.Prime]

theorem maximalProPQuotient_holds : Quo_Cut p := MaximalProPQuotient.maximalProPQuotient_exists p
theorem levelTrees_holds : LevelTrees p := Lv.levelTrees_of_quotient p (maximalProPQuotient_holds p)
theorem oneCuspOpenSubgroup_holds : OneCaseStatement p := Lv.oneCuspOpenSubgroup_of_levelTrees p (levelTrees_holds p)
theorem levelTreeComparison_Exa : Exa_Cut p := Lv.level_exactness_of_levelTrees p (levelTrees_holds p)
theorem twistedConjugationAction_holds₂ : TwistedConjugationAction p := Tw.tw_main p (maximalProPQuotient_holds p) (levelTrees_holds p) (oneCuspOpenSubgroup_holds p)
theorem levelKernelGroupsProperty_holds : LevelKernelGroupsProperty p := MaximalProPQuotient.levelKernelGroupsProperty_of_levelTrees p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (twistedConjugationAction_holds₂ p)
theorem invertedEdgeVanishes_holds : InvertedEdgeVanishes p := CharacterCounting₂.invertedEdgeVanishes_of_levelTrees p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (levelKernelGroupsProperty_holds p)
theorem levelTreeComparison_A : A_Cut p := CharacterCounting₂.rank_lower_bound_of_levelTrees p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (levelKernelGroupsProperty_holds p) (levelTreeComparison_Exa p)
theorem levelTreeComparison_B : B_Cut p := CharacterCounting₂.rank_upper_bound_of_levelTrees p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (levelKernelGroupsProperty_holds p) (invertedEdgeVanishes_holds p)
theorem levelTreeComparison_G : G_Cut p := Ch.level_graph_properties_of_levelTrees (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (invertedEdgeVanishes_holds p)
theorem levelTreeComparison_Fld : Fld_Cut p := Fd.fd_top p (oneCuspOpenSubgroup_holds p) (levelKernelGroupsProperty_holds p) (twistedConjugationAction_holds₂ p) (invertedEdgeVanishes_holds p)
theorem levelTreeComparison_Eq : Eq_Cut p :=
  Ch.equality_case_of_rank_bounds (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (twistedConjugationAction_holds₂ p) (invertedEdgeVanishes_holds p) (levelTreeComparison_A p) (levelTreeComparison_B p) (levelTreeComparison_Fld p)
theorem levelTreeComparison_Good : Good_Cut p := Gd.good_of_bivalent_contraction p
theorem levelTreeComparison_Fix : Fix_Cut p := Gd.le_edgeGroup_of_fixes_two_vertices p
theorem levelTreeComparison_Ell2 : FewerEdgesLargerVertexGroups p := Gd.fewerEdgesLargerVertexGroups_holds p
theorem levelComparison_NS_holds : TowerGroupHasNoNode₂ p := NoNodeOpenStabilisers.towerGroup_has_no_node p
theorem vertexImageHasNoNode_holds₂ : VertexImageHasNoNode p := NoNodeOpenStabilisers.vertexImageHasNoNode_of_towerGroup p (maximalProPQuotient_holds p) (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (levelKernelGroupsProperty_holds p) (twistedConjugationAction_holds₂ p) (invertedEdgeVanishes_holds p)
  (levelTreeComparison_Fld p) (levelTreeComparison_Eq p) (levelComparison_NS_holds p)
theorem levelTreeComparison_Bld : Bld_Cut p :=
  Id.image_graph_construction p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (levelKernelGroupsProperty_holds p) (twistedConjugationAction_holds₂ p) (invertedEdgeVanishes_holds p) (levelTreeComparison_Fld p) (levelTreeComparison_Eq p)
theorem levelTreeComparison_Id : Id_Cut p := Id.id_main p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (invertedEdgeVanishes_holds p) (levelTreeComparison_Eq p) (levelTreeComparison_Bld p)
  (levelTreeComparison_Good p) (levelTreeComparison_Fix p) (levelTreeComparison_Ell2 p) (vertexImageHasNoNode_holds₂ p)
theorem chainsModProPResidual_holds : ChainsModProPResidual p := Ch.level_chains_of_levelTrees (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (invertedEdgeVanishes_holds p) (levelTreeComparison_Eq p) (levelTreeComparison_Id p)
theorem riemannHurwitzFormula_holds : RiemannHurwitzFormula p := Un.riemannHurwitzFormula_of_levelTrees p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (twistedConjugationAction_holds₂ p) (levelTreeComparison_Fld p) (levelTreeComparison_Eq p)
theorem unramifiedOfTrivialVertexKernels_holds : LevelExtensionStatement p :=
  Un.unramifiedOfTrivialVertexKernels_of_riemannHurwitz p (levelTrees_holds p) (oneCuspOpenSubgroup_holds p) (levelKernelGroupsProperty_holds p) (invertedEdgeVanishes_holds p) (levelTreeComparison_Id p) (riemannHurwitzFormula_holds p)

end AbsoluteGrothendieck.LevelTreeComparison
