import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
def ZeroFreeDiscConjugatesMissPoint : Prop := ForallTowerCharacterData fun p _ X ζ O τ => ∀ w₁ w₂ y₁ y₂ ξ, ∀ O₁ ≤ O, LiesOverDiscBoundary p w₁ y₁ → LiesOverDiscBoundary p w₂ y₂ → F.IsLeadApproximation X.T w₂ X.D ζ τ ξ (w₂ ξ) → ∃ u ∈ fx (Qb p) X.T.af O₁, (∀ d ∈ O, DiscValueCondition p w₁ (X.T.af d u) ∧ DiscValueCondition p w₂ (X.T.af d u)) ∧ DiscFieldCondition u (fx (Qb p) X.T.af O₁) ∧ (∃ y ∈ fx (Qb p) X.T.af O, Transcendental (Qb p) y ∧ HasNoPoleOverDisc p u y) ∧
  ∀ S, S = {w | w = w₁ ∨ w = w₂ ∨ LiesOverDiscBoundary p w u} → ∀ γ > 0, ∃ ω ∈ fx (Qb p) X.T.af O, (∀ a, HasNoPoleOverDisc p u a → HasNoPoleOverDisc p u (X.D a / ω)) ∧ (∀ w ∈ S, F.IsLeadApproximation X.T w X.D ζ τ ω (γ * w ω)) ∧
    ∀ O' ≤ O, ∀ e : O'.toSubgroup →* Multiplicative ℤ_[p], (O'.toSubgroup.subgroupOf O).Normal → Continuous e → ∀ ε > 0, ∃ φ ∈ fx (Qb p) X.T.af O', HasNoPoleOverDisc p u φ ∧ ∀ w ∈ S, F.IsLeadApproximation X.T w X.D ζ e (φ * ω) ε
def OfV : Prop := (ZeroFreeDiscConjugatesMissPoint → ZeroFreeDiscWithParameter) ∧ (H1 → H2 → H3 → H4 → G6 → G7 → RadiiStatement → RemovingPoles → InertiaFieldSmooth → DiscPointValues → ZeroCountStableAndBoundedBelow → ZeroFreeDiscConjugatesMissPoint) ∧ (H4 → ZeroFreeDiscConjugatesMissPoint → InertiaFieldSmooth → F1 → G5 → LastStepIsDerivationSeries → UnramifiedTowersVanish)
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
