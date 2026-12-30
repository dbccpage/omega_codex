import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GraphOfGroupsReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Reduction
namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.Top
variable (p : ℕ) [Fact p.Prime]

theorem stableClassGraphOfGroups_of_vertexGroups (hV : VertexGroupsMarkedByEdges p) : StableClassGraphOfGroups p :=
  stableClassGraphOfGroups_of_tree_properties p (existsTreeNoPartCoboundary_holds p) (EffectiveTreeProperty.tr_reps_main p) hV (EffectiveTreeProperty.tr_conn_main p) (EffectiveTreeProperty.tr_pert_main p)
    (fixesTwoVerticesFixesEdge_holds p) (nearOneKeepsStabilisers_holds p) (crossingHomNeZero_holds p)

theorem closedGraphOfGroupsTheorem_of_vertexGroups (hV : VertexGroupsMarkedByEdges p) : ClosedGraphOfGroupsTheorem p := closedGraphOfGroupsTheorem_of_graphOfGroups p (stableClassGraphOfGroups_of_vertexGroups p hV)

theorem conditionDAtNode_of_vertexGroups (hV : VertexGroupsMarkedByEdges p) : ConditionDOfWAtNode p :=
  conditionDAtNode_of_graphOfGroups p (stableClassGraphOfGroups_of_vertexGroups p hV) (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.eigenvectorLinearPartsSpan_of_vertexTheorem p (z1v_of p (graphOfGroupsPairedFlags_of_vertexGroupsMarkedByEdges p hV)))

theorem conditionDAtCuspsGaloisExtension_of_vertexGroups (hV : VertexGroupsMarkedByEdges p) : ConditionDOfWAtCuspsGaloisGroupExtension p :=
  conditionDAtCuspsGaloisExtension_of_cusps p (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.conditionDOfWAtCusps_of_vertexTheorem p (z1v_of p (graphOfGroupsPairedFlags_of_vertexGroupsMarkedByEdges p hV)))

end AbsoluteGrothendieck.ClosedSurfaceGroups
