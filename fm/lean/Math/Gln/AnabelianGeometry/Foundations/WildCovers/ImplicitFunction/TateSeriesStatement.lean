import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.CanonicalCurveBranches

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

def PowerSeriesIsTateSeriesOnPolydisc : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (h : ℕ) (z : (Fin h → ℂ_[q]) → ℂ_[q])
    (p : FormalMultilinearSeries ℂ_[q] (Fin h → ℂ_[q]) ℂ_[q]) (e : Fin h → ℂ_[q]) (r : ENNReal)
    (ε : ℝ), HasFPowerSeriesOnBall z p e r → 0 < ε → ENNReal.ofReal ε < r → L6_Tate e ε z

end Y
end PadicSections
