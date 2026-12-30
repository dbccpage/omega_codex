import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GraphOfGroupsReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.CuspPreservingSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.ConjugatorsNearOne
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.WeightOrthogonality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.Weights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.CyclotomicPower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.GraphOfGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.OpenSubgroups


namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.ProPTreeDecomposition
variable (p : ℕ) [Fact p.Prime]

theorem stableClassGraphOfGroups_of_tree_properties_atEveryPrime (hTD : ExistsTreeNoPartCoboundary p) (hRE : ExistsRepresentatives p) (hV : VertexGroupsMarkedByEdgesAtEveryPrime p) (hCO : ConnectednessViaSurjection p)
    (hPE : FixesEdgeAtVertex p) (hST : FixesTwoVerticesFixesEdge p) (hNE : NearOneKeepsStabilisers p) (hU : CrossingHomNeZero p) : StableClassGraphOfGroupsAtEveryPrime p :=
  Top.stableClassGraphOfGroups_of_tree_steps_atEveryPrime p hTD hRE hV hCO hPE hST hNE hU (EdgeClassDual.edgeClassDual_vanishes_on_stabilizers p)

theorem stableClassCyclotomic_of_graphOfGroups_atEveryPrime (hG : StableClassGraphOfGroupsAtEveryPrime p) : StableClassCyclotomicAtEveryPrime p :=
  Top.stableClassCyclotomic_of_primitive_atEveryPrime p (AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup.fr_prim_main p) (Top.hypothesesPassToOpen_holds_atEveryPrime p)
    (Top.chi0_of_atEveryPrime p (StableClasses.stableClassMemClosed_holds_atEveryPrime p) (StableClasses.elementHasWeightClosed_holds_atEveryPrime p) (StableClasses.weightsOrthogonal_closed_holds_atEveryPrime p) hG (VertexGaloisAction.sectionKeepingCuspClasses_holds_atEveryPrime p))

end AbsoluteGrothendieck.ClosedSurfaceGroups
