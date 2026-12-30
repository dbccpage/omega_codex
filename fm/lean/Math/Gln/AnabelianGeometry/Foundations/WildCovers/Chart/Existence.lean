import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.GeometricData
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.NumericalBounds
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.ConjugateIndependence
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.SeriesEvaluation
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.MatrixLogarithmPolydisc
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.Main

open Matrix

namespace PadicSections
namespace Y

variable {q : ℕ} [Fact q.Prime] {h d : ℕ}

theorem exists_chart_of_allBranchConditions (hq : q ≠ 2) (g : WildBranchData q h d) (hg : AllBranchConditions g) :
    ∃ (ε : ℝ) (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]) (m : ℕ) (N : Matrix (Fin h) (Fin h) ℚ_[q]),
      ChartIndependenceHypotheses (g.chart ε z (g.A m) N (g.ps m)) ∧ ChartPrimitivesConverge (g.chart ε z (g.A m) N (g.ps m)) ∧
        ChartScalarOfDependent (g.chart ε z (g.A m) N (g.ps m)) :=
  exists_chart_of_branchData branch_implicit_function_on_disc matrixLogExists_holds expFlowPreservesPolydisc_holds isometryEquivarianceOfCoeffAction_holds conjugateCoordinatesIndependent_holds conjugateScalarCriterion_holds
    dependentOfMemSpanPair_holds matrixLogNeZero_holds existsInvPowLeDiv_holds invLtExpRadius_holds hq g hg

end Y
end PadicSections
