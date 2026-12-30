import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.R

structure Hy : Prop where
  base : Base
  p1 : P1.All
  p2 : FreeProfiniteGroupLemmas.All
  p3 : ModuliFrameLemmas.All
  ta : T.PathGroupTopologyFacts
  tb : T.ConfigurationFibrationFacts
  tc : T.BraidGroupFacts

end PadicSections.GrothendieckTeichmullerTheory.R
