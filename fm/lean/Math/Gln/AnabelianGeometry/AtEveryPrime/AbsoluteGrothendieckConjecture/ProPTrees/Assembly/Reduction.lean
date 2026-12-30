import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Reduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.Double.ActionExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.Double.CuspNodeFamily
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.Double.GraphOfGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.GaloisMain
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConstantExponent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.PairedFlags
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.Top

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertexGroupsMarkedByEdges_of_jumps_of_freeness_atEveryPrime (hD : ConnectingMapJumps p) (hR : VertexEdgeRelationWithUnitsAtEveryPrime p) (hF : FreenessStep p) : VertexGroupsMarkedByEdgesAtEveryPrime p :=
  MarkedVertexGroups.vertexGroupsMarkedByEdges_of_steps_atEveryPrime p hR (TreeRankCount.cnt_main p) (vertexGroupRankSum_holds p) hD hF (FreeFundamentalGroup.fr_fd_main p) (treeForOpenNormalSubgroup_holds p)
    (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_main p)

theorem graphOfGroupsFromNodes_of_vertexGroupsMarkedByEdges_atEveryPrime (hV : VertexGroupsMarkedByEdgesAtEveryPrime p) : GraphOfGroupsFromNodesAtEveryPrime p :=
  DoubleActionExtension.graphOfGroupsFromNodes_of_actionExtendsToDouble_atEveryPrime p (DoubleActionExtension.familyHypotheses_holds₂_atEveryPrime p) (TreeCuspOrthogonality.orthogonalityOneCusp_holds p) (existsTreeNoPartCoboundary_holds p) (EffectiveTreeProperty.tr_reps_main p) hV
    (VertexGroupSides.s2_side_main p) (coboundaryOnStabilisers_holds p) (EffectiveTreeProperty.tr_conn_main p) (EffectiveTreeProperty.tr_pert_main p) (fixesTwoVerticesFixesEdge_holds p)
    (nearOneKeepsStabilisers_holds p) (DoubleActionExtension.actionExtendsToDouble_holds_atEveryPrime p)

theorem actsOnReducedProPTree_of_vertexGroupsMarkedByEdges_atEveryPrime (hV : VertexGroupsMarkedByEdgesAtEveryPrime p) : ActsOnReducedProPTreeAtEveryPrime p := actsOnReducedProPTree_of_existsTreeNoPartCoboundary_atEveryPrime p (existsTreeNoPartCoboundary_holds p) (EffectiveTreeProperty.tr_reps_main p) hV

theorem graphOfGroupsPairedFlags_of_vertexGroupsMarkedByEdges_atEveryPrime (hV : VertexGroupsMarkedByEdgesAtEveryPrime p) : GraphOfGroupsPairedFlagsAtEveryPrime p :=
  z1p_of_atEveryPrime p (VertexGroupAction.stab_main_atEveryPrime p) (graphOfGroupsFromNodes_of_vertexGroupsMarkedByEdges_atEveryPrime p hV) (VertexGroupAction.edgeGroupsCyclotomicAction_holds_atEveryPrime p) (VertexGroupAction.cyclotomicActionWeightOne_holds_atEveryPrime p)
    (VertexGroupAction.galois_stableUnderOpenSubgroup_holds₃_atEveryPrime p) (FreeSystemCharacters.finiteRankClosedSubgroupRetract_holds p)

end

end AbsoluteGrothendieck.ProPTreeDecomposition.Top
