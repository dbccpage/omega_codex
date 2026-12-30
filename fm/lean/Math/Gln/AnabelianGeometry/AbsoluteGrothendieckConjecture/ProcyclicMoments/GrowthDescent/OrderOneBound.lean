import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.KernelSubgroupChart
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneOnLattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitBound.Main

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
variable (p : ℕ) [Fact p.Prime]

theorem p1_of_orbit (hO : FreeCellOrbitBound p) : P1_Cut p :=
  p1_of p (latticeOrderOneBound_holds p) (groupOrbitBound_of_adaptedBasis p (basis_of p (AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.adaptedFormMatrix_holds p)) (chartSubgroupConstruction_holds p) hO)

theorem momentVanishingWithoutRank_of_orbit (hOL : AbsoluteGrothendieck.ScaledProcyclicMoments.OrderOneCellMassBound p) (hO : FreeCellOrbitBound p) (hS : S_Cut p)
    (hCL : AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.NonEigenvectorSetOpen p) : AbsoluteGrothendieck.ScaledProcyclicMoments.MomentVanishingWithoutRank p :=
  momentVanishingWithoutRank_of_nonEigenvectorSetOpen p hOL (p1_of_orbit p hO) hS hCL

theorem p1_main : P1_Cut p := p1_of_orbit p (AbsoluteGrothendieck.ScaledProcyclicMoments.P1.orbit_main p)

end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
