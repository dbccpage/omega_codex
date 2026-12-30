import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GraphFundamentalGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisActionGeneral
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main

namespace AbsoluteGrothendieck.NodalDataConverse
variable (p : ℕ) [Fact p.Prime]

theorem vertex_curve_local_property_holds : Loc_Cut p := Lc.lc_loc (MarkedGraphOfGroups.induced_isomorphism_inputs_hold p) (SmoothCurveNoNode.curveGroupIsMarkedExtension_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p))
theorem edge_group_property_holds : Edge_Cut p := Lc.lc_edge (MarkedGraphOfGroups.parameterKummerCocycle_holds₂ p)
theorem gluedExtension_curves_and_classes : Re_Cut p := re_main (MarkedGraphOfGroups.induced_isomorphism_inputs_hold p) (MarkedGraphOfGroups.extensionIsoFromTowers_holds p) (MarkedGraphOfGroups.vertexStabiliserProperties_holds p) (MarkedGraphOfGroups.graphRigidityAndAction_holds₂ p)
theorem proPNodalDatumRealised_of_hodgeTate_of_nodes (hH : HT_Cut p) (hN : Nod_Cut p) : ProPNodalDatumRealised p := as_ex (groupProperty_holds₂ p) (graph_group_limit_property_holds p) (amalgamation_holds p) hH
  (gluedExtensionWeightCondition_holds p) hN (reMarking_holds p) (vertex_curve_local_property_holds p) (edge_group_property_holds p) (gluedExtension_fixes_graph p) (gluedExtension_curves_and_classes p)

end AbsoluteGrothendieck.NodalDataConverse
