import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Assembly
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.WindingPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.WindingPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.WindingPart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.OrderPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.OrderPart04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Arc
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Main

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace H1Top

theorem sep (cn : ConfigurationFact) (hty : T.HomotopyStatement) (cvx : T.Cvx) (tc : T.ClusterTurnsExistAndConjugate) (tp : ModuliFrameLemmas.TurnTransport) (fr : ModuliFrameLemmas.FrameProperties₂) : ModuliFrameLemmas.SeparatedClustersFrame :=
  SeparatedTwistLoops.main cn tc tp fr NestedScales.main LaminarTelescoping.main (SeparatedConfigurationPath.main cn NestedScales.main) (SeparationEstimate.main cvx hty NestedScales.main)
    ConvexSeparation.main

theorem half (h1 : P1.All) (cn : ConfigurationFact) (nf : ContinuousNormalForm) (up : Up) (hty : T.HomotopyStatement) (cvx : T.Cvx) (tc : T.ClusterTurnsExistAndConjugate) :
    ModuliFrameLemmas.FrameProperties₂ ∧ ModuliFrameLemmas.TurnTransport ∧ ModuliFrameLemmas.WindingStatement ∧ ModuliFrameLemmas.LaminarListsHaveOrders ∧ ModuliFrameLemmas.SeparatedClustersFrame ∧ ModuliFrameLemmas.TorusReordering ∧ ModuliFrameLemmas.ArcLoopsArePositiveMultiTwists ∧ ModuliFrameLemmas.ForgetSurjective ∧ ModuliFrameLemmas.CompatibleIntervalsLift := by
  have tp : ModuliFrameLemmas.TurnTransport := TurnRotationClass.main hty
  have fr : ModuliFrameLemmas.FrameProperties₂ := OrderedIntervalTurns.main cn tc tp
  have wd : ModuliFrameLemmas.WindingStatement := H1Asm.wd_of (WindingFunctorExistence.main h1) (WindingLiftAdditive.main h1)
    (WindingContinuity.main h1 nf (WindingFunctorExistence.main h1) (WindingLiftAdditive.main h1))
  have ord : ModuliFrameLemmas.LaminarListsHaveOrders := H1Asm.ord_of LaminarSiblingOrder.main LaminarBallOrder.main
  have sp : ModuliFrameLemmas.SeparatedClustersFrame := sep cn hty cvx tc tp fr
  exact ⟨fr, tp, wd, ord, sp, LaminarSeparatedConfiguration.main cn tc tp fr sp, ArcTwist.main cn fr ord sp, ForgetfulMapSurjective.main up,
    LaminarIntervalHull.main⟩

end H1Top
end PadicSections.GrothendieckTeichmullerTheory
