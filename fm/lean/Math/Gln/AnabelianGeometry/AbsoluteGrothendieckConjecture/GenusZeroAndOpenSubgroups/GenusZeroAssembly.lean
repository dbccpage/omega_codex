import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GraphFlows.EdgePairs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GraphFlows.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspidalElements.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspidalElements.MirrorDouble
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroTree.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.QuotientWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingCusps

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.TopA
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def genusZeroSupportConditional : Prop := NoncuspidalNotConjIntoMirror p → MirrorSide p → FlowsByCuspEdges p → TreeCrossingHom p → GenusZeroTreeStatement p → G1Q_Cut p →
  CuspFilling p → GenusZeroSupportStructure p

theorem genusZeroWeightsZeroOne_of_finiteStructureReduction (hNC : NoncuspidalNotConjIntoMirror p) (hMIR : MirrorSide p) (hcuspEdgeFlows : FlowsByCuspEdges p)
    (hUNIT : TreeCrossingHom p) (hOrthogonalTreeFlows : GenusZeroTreeStatement p) (hG1Q : G1Q_Cut p) (hQUO : CuspFilling p)
    (hBUN : LaminarFamilySingletons p) (hZ0 : genusZeroSupportConditional p) (hLaminarFamilyFunctions : FiniteStructureReduction p) : GenusZeroStatement p :=
  hLaminarFamilyFunctions (hZ0 hNC hMIR hcuspEdgeFlows hUNIT hOrthogonalTreeFlows hG1Q hQUO) hBUN

theorem genusZeroWeightsZeroOne_of_support_of_laminar (hZ : GenusZeroSupportStructure p) (hBUN : LaminarFamilySingletons p) : GenusZeroStatement p :=
  LaminarFamilyFunctions.fin0_main p hZ hBUN

theorem genusZeroWeightsZeroOne_of_supportStructure (hZ : GenusZeroSupportStructure p) : GenusZeroStatement p := genusZeroWeightsZeroOne_of_support_of_laminar p hZ (GraphFlows.laminarFamilySingletons_holds p)

theorem genusZeroSupportStructure_of_conditional (hZ0 : genusZeroSupportConditional p) : GenusZeroSupportStructure p :=
  hZ0 (CuspidalElements.noncuspidalNotConjIntoMirror_holds p) (CuspidalElements.mirrorSide_holds p) (GraphFlows.graph_main p) (CrossingHomomorphism.unit_cut p) (OrthogonalTreeFlows.genusZeroTreeStatement_holds p)
    EquivariantQuotient.g1q_main EquivariantQuotient.quo_main

theorem genusZeroWeightsZeroOne_of_conditional (hZ0 : genusZeroSupportConditional p) : GenusZeroStatement p := genusZeroWeightsZeroOne_of_supportStructure p (genusZeroSupportStructure_of_conditional p hZ0)

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.TopA
