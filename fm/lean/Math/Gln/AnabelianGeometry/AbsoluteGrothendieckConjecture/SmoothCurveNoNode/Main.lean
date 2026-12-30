import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.TowerEmbedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.FullTowerNoNode
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.SemidirectProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.VertexCurve.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.ExtensionFromSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IndependentForms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.GroupTheory.EquivalentForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.GroupTheory.OpenNormalSubgroupReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.LocalSection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.SmoothCurveNoNode
open AbsoluteGrothendieck.ProPCurveIsomorphisms
variable (p : ℕ) [Fact p.Prime]

theorem connectingDifferentialProperties_holds : ConnectingDifferentialProperties p := R.om1 p
theorem smoothCurveNoNode_Key1 : KeyBranchesThroughOneClass p := R.key1 p (isomorphism_hypotheses_hold p).w.w
theorem two_independent_forms_holds : Two_Cut p := IndependentForms.two_independent_forms_of_centreless (centralisers_torsion_holds p) (TowerFormsPoints.genusZeroGroupCentreless_holds p (isomorphism_hypotheses_hold p).w.w)
theorem smoothCurveNoNode_Emb : Emb_Cut p := TowerAssembly₂.full_tower_embeds_tower_with_node (isomorphism_hypotheses_hold p).w.w (two_independent_forms_holds p)
theorem smoothCurveNoNode_Fin : Fin_Cut p := TowerAssembly₂.no_node_of_contains_full_tower
theorem vertex_curve_holds : Vtx_Cut p := VertexCurve.vertex_curve_of_places (place_stabilisers_holds p) (centralisers_torsion_holds p)
theorem smoothCurve_NS_holds : NoStableClassFormsEquivalent p := ProcyclicGroupTheory.noStableClassFormsEquivalent_holds p
theorem smoothCurve_WE_holds : ExtensionHypothesisOfSection p := TowerAssembly₂.extensionHypothesisOfSection_holds
theorem smoothCurveNoNode_Red : Red_Cut p := ProcyclicGroupTheory.noStableClass_of_open_normal_subgroup p (TowerFormsPoints.genusZeroGroupCentreless_holds p (isomorphism_hypotheses_hold p).w.w)
theorem curve_group_section_holds : CurveGroupHasMarkedSection p := LocalSection.curve_group_section_of_inputs (isomorphism_hypotheses_hold p)
theorem smoothCurveNoNode_Hyp : Hyp_Cut p := TowerAssembly₂.semidirectProduct_isMarkedExtension (smoothCurve_WE_holds p)
variable (hN : MarkedGraphOfGroups.NodalStatement p)
include hN
theorem coreStatement_holds₂ : CoreStatement₂ p := TowerAssembly₂.coreStatement_of_intermediate (isomorphism_hypotheses_hold p) hN (smoothCurveNoNode_Emb p) (smoothCurveNoNode_Fin p) (vertex_curve_holds p) (smoothCurve_NS_holds p)
  (smoothCurveNoNode_Hyp p) (smoothCurveNoNode_Red p) (centralisers_torsion_holds p) (stableOpenNormalSubgroups_holds p) (tower_restriction_holds p)
theorem smoothCurveGroupNoNode_holds : SmoothCurveGroupNoNode p := TowerAssembly₂.smoothCurveGroupNoNode_of_curveGivesTower (isomorphism_hypotheses_hold p) (coreStatement_holds₂ p hN) (cuspSectionOpenSubgroup_holds p) (place_stabilisers_holds p) (curveGivesTower_holds₄ p)
theorem curveGroupIsMarkedExtension_holds : CurveGroupIsMarkedExtension p :=
  TowerAssembly₂.curveGroupIsMarkedExtension_of_noNode (isomorphism_hypotheses_hold p) (smoothCurveGroupNoNode_holds p hN) (smoothCurve_NS_holds p) (smoothCurve_WE_holds p) (curve_group_section_holds p)
theorem smoothCurveExtensionNoNode_holds : SmoothCurveExtensionNoNode p := TowerAssembly₂.smoothCurveExtensionNoNode_of_isMarkedExtension (curveGroupIsMarkedExtension_holds p hN)
theorem curveGroupIffCuspSection_holds : CurveGroupEquivalence p := TowerAssembly₂.curveGroupIffCuspSection_of_noNode (isomorphism_hypotheses_hold p) (CurveSurfaceGroup.curveGroup_hypotheses_hold p).lang (localTheoremPositiveCusps_holds p) (smoothCurveGroupNoNode_holds p hN)
theorem curveGroupIffMarkedExtension_of_localTheorem₂ (hT : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCusp p) : MarkedExtensionIsCurveGroupIff p := TowerAssembly₂.curveGroupIffMarkedExtension_of_localTheorem (curveGroupIsMarkedExtension_holds p hN) hT
theorem existsCurveGroupWithCuspSection_holds : ExistsCurveGroupInstance p := TowerAssembly₂.existsCurveGroupWithCuspSection_of_noNode (CurveSurfaceGroup.existsGraphMovingExtension_holds₂ p) (smoothCurveGroupNoNode_holds p hN)
theorem existsCurveGroupExtension_holds : SurfaceGroupExample p := TowerAssembly₂.existsCurveGroupExtension_of_cuspSection (existsCurveGroupWithCuspSection_holds p hN) (smoothCurve_NS_holds p) (smoothCurveNoNode_Hyp p)

end AbsoluteGrothendieck.SmoothCurveNoNode
