import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.LaurentPolynomials
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X}

theorem lp_of_ev_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → LaurentPolynomialChartBoundAtEveryPrime := fun E p _ X h2 c =>
  have E := fun z => (((E p X h2).2 _ c.tr).2.1 z).1
  ⟨fun a _ M0 => ⟨bounded_laurent_term E a, fun h => chart_Bd_sum _ _ M0 fun i _ => h i⟩, fun k _ _ => exists_laurent_quotient_bounded E k⟩

end ProPGrothendieck.SenTheoryCharts
