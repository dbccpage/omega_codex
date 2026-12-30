import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.TrivialCharacterValue

namespace AbsoluteGrothendieck.WeightTowerSplitting.Cons
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.WeightTowerSplitting.Ext MvPowerSeries Matrix Module
open AbsoluteGrothendieck.L0 (dZ form)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def co_Cut : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h), A.Ok → A.Plus act →
    (∃ (g : padicIntMvPowerSeries p A.h) (m : Fin A.h → A.P), constantCoeff g ≠ 0 ∧ (∀ l, m l ∈ A.J) ∧
      g • A.ρ = ∑ l, (X l : padicIntMvPowerSeries p A.h) • m l) →
    ∃ (q t : ℕ) (m : Fin q → A.P) (w : Fin t → A.P) (e : Fin A.h → A.P)
      (π : Matrix (Fin A.h) (Fin A.R) (padicIntMvPowerSeries p A.h)) (g μ : padicIntMvPowerSeries p A.h),
      q + t + A.h = A.R ∧ A.kz 1 + A.h = q ∧ (∀ j, m j ∈ A.J) ∧ (∀ i j, A.b (w i) (m j) = 0) ∧
      (∀ l, A.d (e l) = X l) ∧ (∀ j, π *ᵥ m j = 0) ∧ (∀ i, π *ᵥ w i = 0) ∧
      (∀ v, ∑ l, X l * (π *ᵥ v) l = g * A.d v) ∧ ev p 1 g ≠ 0 ∧ ev p 1 μ ≠ 0 ∧
      (∀ ζ, Tor p ζ → ev p ζ g ≠ 0 → LinearIndependent ℂ_[p]
        (Sum.elim (fun j r => ev p ζ (m j r)) (fun i r => ev p ζ (w i r)))) ∧
      (∀ ζ, Tor p ζ → ev p ζ μ ≠ 0 → LinearIndependent ℂ_[p] (fun j r => ev p ζ⁻¹ (m j r))) ∧
      Submodule.span ℂ_[p] (Set.range fun j r => ev p 1 (m j r)) = A.SpanOfValuesAt 1 ∧
      Submodule.span ℂ_[p] (Set.range (Sum.elim (fun j r => ev p 1 (m j r)) (fun i r => ev p 1 (w i r)))) =
        A.SpanOfValuesAt 1 ⊔ A.orthogonalComplementAt 1 ∧
      (∀ i, A.d (w i) = 0) ∧ ∃ (g0 : padicIntMvPowerSeries p A.h) (c : Fin q → padicIntMvPowerSeries p A.h), ev p 1 g0 ≠ 0 ∧
        g0 • A.ρ = ∑ j, c j • m j

end
end AbsoluteGrothendieck.WeightTowerSplitting.Cons
