import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.TraceBoundAssembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.SecondOrderEstimate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LatticeTrace

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ap_thm (hD1 : D1_Cut p) (hC1 : C1_Cut p) (hLev : levelSubgroupIsKernel p) (hSh : crossedHomsLevelHomsCorrespondence p) :
    traceBoundOfPresentation p :=
  traceBoundOfPresentation_of_traceBoundAtLevel p (ap2_eig p) (ap_lvl p (ap_trR p) (ap2_trZ p) hLev hSh) hD1 hC1 hLev

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
