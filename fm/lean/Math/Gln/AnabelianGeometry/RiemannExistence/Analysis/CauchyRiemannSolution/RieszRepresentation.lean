import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings
import Gln.AnabelianGeometry.RiemannExistence.Analysis.WeightedInequality
import Gln.AnabelianGeometry.RiemannExistence.Analysis.CauchyRiemannSolution.SolutionFromInequality

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

theorem solve_dbar {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S} (hc : Cov S Y p)
    (g : Y → ℂ) (hg : SmoothY p g) (hs : HasCompactSupport g) :
    ∃ u : Y → ℂ, LocIntY p Set.univ u ∧
      Integrable (fun z : ℂ => trY p (fun y => ‖u y‖ ^ 2) z / (1 + ‖(z : ℂ)‖ ^ 2)) ∧
      ∀ a : Y → ℂ, SmoothY p a → HasCompactSupport a →
        ∫ z, fibreTrace₂ p (fun y => u y * dbarOnCover p a y) z = - ∫ z, fibreTrace₂ p (fun y => g y * a y) z :=
  solve_dbar_of_ineq hc (fun a ha has R hR => ineq_one hc a ha has R hR) g hg hs

end NonPolarizableAndCovers

end
