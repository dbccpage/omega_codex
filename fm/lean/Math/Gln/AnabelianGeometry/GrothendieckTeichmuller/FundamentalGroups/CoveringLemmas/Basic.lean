import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
namespace PadicSections.GrothendieckTeichmullerTheory
structure BaseFacts : Prop where
  b : Base
  p1 : P1.All
  p2 : FreeProfiniteGroupLemmas.All
  p3 : ModuliFrameLemmas.All
  ta : T.PathGroupTopologyFacts
  tb : T.ConfigurationFibrationFacts
  pu : GaugePushforward
  lu : LambdaIsUnit
  ge : StructureGaugeEquivalence
  zl : RankOrderedLabelCondition
  lim : GaugeAtArcLimit
end PadicSections.GrothendieckTeichmullerTheory
