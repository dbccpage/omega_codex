import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
def FiniteIndexPartNonscalar : Prop := ForallMovingPointData fun p _ _ _ _ χ X => ∀ β m ψ (Δ U : Subgroup X.E), X.IsCharacterOfSlopeAndLevel ψ β m → ¬ p ^ m ∣ β → (∀ e ∈ Δ, χ (X.M.π e) = 1) → U.relIndex Δ ≠ 0 → ∀ g ∈ Δ, ∀ h ∈ Δ, X.SquaresOfActionsDoNotCommute ψ g h →
  ∃ u ∈ U ⊓ Δ, ∀ c : ℂ_[p], ¬ X.LiftActsBy ψ u (c • 1)
def NonscalarImplication : Prop := P0 → FiniteIndexPartNonscalar
end ProPGrothendieck.FourPuncturedLine
