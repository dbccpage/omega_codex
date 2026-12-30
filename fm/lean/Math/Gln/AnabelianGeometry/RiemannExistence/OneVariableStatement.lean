import Gln.AnabelianGeometry.RiemannExistence.IntermediateStatements
import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open Polynomial

def P8P : Prop := ∀ {S : Set ℂ} {Y : Type} [TopologicalSpace Y] (p : Y → Base S) (hc : Cov S Y p)
    (Z : Finset ℂ) (c : Y → ℂ), ∃ f : Y → ℂ, Continuous f ∧ (∀ y, ((p y : Base S) : ℂ) ∈ Z → f y = c y) ∧
      ∃ a : ℕ → ℂ[X], ∀ (w : Base S) (j : ℕ),
        ((hc.fib w).toFinset.val.map (fun y => X - C (f y))).prod.coeff j = (a j).eval (w : ℂ)

def GenericLineReduction : Prop := P8P → A5P

end NonPolarizableAndCovers

end
