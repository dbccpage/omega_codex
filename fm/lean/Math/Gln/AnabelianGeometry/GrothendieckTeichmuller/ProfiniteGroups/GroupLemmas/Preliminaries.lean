import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
structure PureBraidPremises : Prop where
  h1 : P1.All
  h2 : FreeProfiniteGroupLemmas.All
  cn : ConfigurationFact
  nf : ContinuousNormalForm
  up : Up
  sb : ModuliFrameLemmas.BraidRelationsLastPoint
  fr : ModuliFrameLemmas.FrameProperties₂
  on : ModuliFrameLemmas.ForgetSurjective
  wd : ModuliFrameLemmas.WindingStatement
  ord : ModuliFrameLemmas.LaminarListsHaveOrders
  tp : ModuliFrameLemmas.TurnTransport
  sep : ModuliFrameLemmas.SeparatedClustersFrame
  ro : ModuliFrameLemmas.TorusReordering
  arc : ModuliFrameLemmas.ArcLoopsArePositiveMultiTwists
  li : ModuliFrameLemmas.CompatibleIntervalsLift
end PadicSections.GrothendieckTeichmullerTheory
