import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.Integrality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Cyclotomic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.DiscretePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.UniformContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.ChartRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.ChartRingFinite
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.ApproximatePowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.ConjugateAbsoluteValue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.Unramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.AlgebraicClosureDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.TameCovers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.NormalizedTrace

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem integralClosureProjective_holds : IntegralClosureProjective := fr_holds
theorem du_holds₂ : TraceDualSize := traceDualSize_holds
theorem li_holds₃ : InertiaLifting := inertiaLifting_holds
theorem cy_holds₂ : CyclotomicTowerNorms := cyclic_auxiliary_statement_holds
theorem mo_of_ev_ku_lp_gm : PlaceValuesAndConjugacy → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → CompletedChartRingExists := completedChartRingExists_of_maximumPrinciple
theorem uc_of_ev_ku_lp_gm : PlaceValuesAndConjugacy → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → UnramifiedContinuity := uniformContinuity_of_maximumPrinciple
theorem rr_of_ev_cy_ku_lp_gm : PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → ChartRingProperties := fun a b c d e => rr_of_ev_cy_ku_lp_gm_rra a b c d e (rra_of_ev_cy_ku_lp_gm a b c d e)
theorem ga_of_ev_ku_lp_gm : PlaceValuesAndConjugacy → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → GeometricTowerGroupStatement := fun a b c d => geometricTowerGroupStatement_of_kummerTowerGroup a b c d tameCover_conjugateAbs
theorem gb_of_ev_ku_ga : PlaceValuesAndConjugacy → KummerTowerGroup → GeometricTowerGroupStatement → TowerGroupStatement := fun a b c => towerGroupStatement_of_geometricTowerGroupStatement a b c gba_holds
theorem almostPurity_of_towerGroupStatement : PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → MaximumPrinciple₂ → ChartRingProperties → IntegralClosureProjective → TraceDualSize → InertiaLifting → TowerGroupStatement → ChartAlmostPurity := fun a b c d e f g h i => tameCover_ap0 a b c d i (tameCover_almostPurity a b c d e f g h)
end ProPGrothendieck.SenTheoryCharts
