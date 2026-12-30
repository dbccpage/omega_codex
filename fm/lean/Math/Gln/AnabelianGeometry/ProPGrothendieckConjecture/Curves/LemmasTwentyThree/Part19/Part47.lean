import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.A.H (PlacesInDistinctOrbits PlaceCondition)
open scoped Pointwise
def constantOfAtMostTwoPoles {p : ℕ} (X : S.CharPTower p) (V : Subgroup X.F) : Prop :=
  (∀ (A B : ValuationSubring X.E) (s t ψ : X.E), X.IsParameterAtPlace A s → X.IsParameterAtPlace B t → PlacesInDistinctOrbits X V ![A, B] → X.IsFixedBySubgroup₆ V ψ → (∀ W, PlaceCondition X V ![A, B] W → ψ ∈ W) → ψ * s ∈ A → ψ * t ∈ B → ∃ c, ψ = algebraMap X.k X.E c) ∧
  ∀ (A : ValuationSubring X.E) (s ψ : X.E), X.IsParameterAtPlace A s → X.IsFixedBySubgroup₆ V ψ → (∀ W, PlaceCondition X V ![A] W → ψ ∈ W) → ψ * s ^ 2 ∈ A → ∃ c, ψ = algebraMap X.k X.E c
end ProPGrothendieck.CurveTowers.W
