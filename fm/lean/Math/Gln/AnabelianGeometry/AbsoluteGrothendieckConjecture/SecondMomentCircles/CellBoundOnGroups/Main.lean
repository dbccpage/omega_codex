import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.FromCellBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.CellBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.ChartPolynomial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.ChartConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.CosetUnionMass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SubgroupCharts.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SubgroupCharts.AutomorphismPowers

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem LevelP_thm (hL4 : SharpPrincipalUnitMassBound p) (hU1 : U1_Cut p) (hIND : TopologicalExistenceClaim p)
    (hUNI : AuxiliaryLinearStatement p) : groupCellBound p :=
  groupCellBound_of_sharpPrincipalUnitMassBound p AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts.existsAbelianisationChart_holds (AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts.chartPowersCongruentOne_of hUNI) hL4 hU1 hIND
    (PolyP_thm p) (RhoP_thm p) (SumP_thm p)

theorem G4_thm (hL4 : SharpPrincipalUnitMassBound p) (hOB : LatticeOrbitBound p) (hU1 : U1_Cut p) (hIND : TopologicalExistenceClaim p)
    (hUNI : AuxiliaryLinearStatement p) : GroupTwoEigenformLemma p :=
  groupTwoEigenformLemma_of_groupCellBound p AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts.existsAbelianisationChart_holds (AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts.chartPowersCongruentOne_of hUNI)
    (LevelP_thm p hL4 hU1 hIND hUNI) hOB hU1 hIND

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
