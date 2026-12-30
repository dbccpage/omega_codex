import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.GraphOfGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.CyclotomicPower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EdgeClassDual.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CappedGroup.HomomorphismExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.Weights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeProduct.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeProduct.Eigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.Primitivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.VertexStep
namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.ProPTreeDecomposition
variable (p : ℕ) [Fact p.Prime]

theorem stableClassGraphOfGroups_of_tree_properties (hTD : ExistsTreeNoPartCoboundary p) (hRE : ExistsRepresentatives p) (hV : VertexGroupsMarkedByEdges p) (hCO : ConnectednessViaSurjection p)
    (hPE : FixesEdgeAtVertex p) (hST : FixesTwoVerticesFixesEdge p) (hNE : NearOneKeepsStabilisers p) (hU : CrossingHomNeZero p) : StableClassGraphOfGroups p :=
  Top.stableClassGraphOfGroups_of_tree_steps p hTD hRE hV hCO hPE hST hNE hU (EdgeClassDual.edgeClassDual_vanishes_on_stabilizers p)

theorem stableClassCyclotomic_of_graphOfGroups (hG : StableClassGraphOfGroups p) : StableClassCyclotomic p :=
  Top.stableClassCyclotomic_of_primitive p (AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup.fr_prim_main p) (Top.hypothesesPassToOpen_holds p)
    (Top.chi0_of p (StableClasses.stableClassMemClosed_holds p) (StableClasses.elementHasWeightClosed_holds p) (StableClasses.weightsOrthogonal_closed_holds p) hG (VertexGaloisAction.sectionKeepingCuspClasses_holds p))

theorem closedGraphOfGroupsTheorem_of_graphOfGroups (hG : StableClassGraphOfGroups p) : ClosedGraphOfGroupsTheorem p :=
  Top.z1c_of p (StableClasses.finitelyManyStableClasses_holds p) (stableClassCyclotomic_of_graphOfGroups p hG) (StableClasses.cyclotomicActionWeightOne_holds₂ p) (StableClasses.weightsOrthogonal_closed_holds p) hG (VertexGaloisAction.actionOnVertexGroup_holds p)
    (CappedGroupWeights₂.homExtendsToOpenSubgroup_holds p) (VertexGaloisAction.sectionKeepingCuspClasses_holds p) (mayerVietorisClosed_holds p)

theorem eigenvectorsOfFreeProduct_holds : EigenvectorsOfFreeProduct p :=
  FreeProPProduct.freeProductEigenvectors_of_parts p (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.homActsByPadicMatrix_holds p) (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p) (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.derivativeCommutesEquivariant_holds p)
    (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.hodgeTate_of_eigenvector_span p) (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span p) (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.cuspSections_basicProperties_holds p) (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.derivativeLeibnizRule_holds p)

theorem conditionDAtNode_of_graphOfGroups (hG : StableClassGraphOfGroups p) (hGB : AbsoluteGrothendieck.TruncatedMagnusSeries.EigenvectorLinearPartsSpan p) : ConditionDOfWAtNode p :=
  Top.conditionDAtNode_of_closedSurfaceGroupTheorem p (Top.hypothesesPassToOpen_holds p) (FixedProcyclicSubgroup.ht_of p hGB (AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃.hypothesesPassToTwist_holds p) (StableClasses.stableClassMemClosed_holds p) (StableClasses.elementHasWeightClosed_holds p)
    (StableClasses.weightsOrthogonal_closed_holds p) hG (VertexGaloisAction.actionOnVertexGroup_holds p) (CappedGroupWeights₂.homExtendsToOpenSubgroup_holds p) (VertexGaloisAction.sectionKeepingCuspClasses_holds p) (FreeProPProduct.freeProduct_two_free_one_letter_holds p) (eigenvectorsOfFreeProduct_holds p)
    (InertiaExtension.descentFromSubgroup_holds₂ p))

end AbsoluteGrothendieck.ClosedSurfaceGroups
