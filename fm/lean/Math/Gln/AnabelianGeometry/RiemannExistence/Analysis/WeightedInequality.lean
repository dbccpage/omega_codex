import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings
import Gln.AnabelianGeometry.RiemannExistence.Analysis.EnergyIdentity
import Gln.AnabelianGeometry.RiemannExistence.Analysis.InequalityFromEnergy

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

theorem ineq_one {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S} (hc : Cov S Y p)
    (a : Y → ℂ) (ha : SmoothY p a) (hs : HasCompactSupport a) (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun z : ℂ => (1 + ‖(z : ℂ)‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z) ∧
    ∫ z in closedBall (0 : ℂ) R, trY p (fun y => ‖a y‖ ^ 2) z ≤
      (1 + R) ^ 2 * ∫ z, (1 + ‖(z : ℂ)‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z :=
  IneqAux.ineq_of_energy hc (fun b hb hbs => energy hc b hb hbs) a ha hs R hR

end NonPolarizableAndCovers

end
