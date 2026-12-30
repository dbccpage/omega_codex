import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
open Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PushforwardRationalBounded : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (S : Finset ℤ_[p]) (u u' : ℤ_[p]) (K κ : ℕ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (γ : ℤ_[p])
    (Y : C(Lat p ι, Lat p ι × Lat p ι)) (g : LocallyConstant (Lat p ι) ℂ_[p]),
    (∀ v ∈ S, v ∈ U2 p) → aeval Φ (∏ v ∈ S, (X - C v)) = 0 → u ∈ S → u' ∈ S →
    ‖u - u'‖ = (p : ℝ) ^ (-(K : ℤ)) → 2 ≤ κ → κ ≤ K →
    (∀ x, s (Φ x) = u * s x) → (∀ x, s' (Φ x) = u' * s' x) →
    (∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) →
    HasOrderTwoGrowth p μ → FT p μ 1 → Rat p μ → Inv p μ Φ → Sc p μ →
    (∀ x, s' x ∈ U2 p →
      s x • (Y x).1 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u)) x ∧
      s' x • (Y x).2 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u')) x) →
    ‖γ - 1‖ ≤ InvPrimePow₂ p κ →
    IsInd p g {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K} →
    FT p (res p μ g) ((p : ℝ) ^ (2 + K - κ)) ∧ Rat p (push p (res p μ g) Y) ∧
      ∃ R₀ : ℝ, BddInd p (push p (res p μ g) Y) R₀

def BoundFromPushforwardBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (S : Finset ℤ_[p]) (u u' : ℤ_[p]) (K κ : ℕ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (G : Type) [Group G] [Finite G] (ρ : G →* Module.End ℤ_[p] (Lat p ι)) (γ : ℤ_[p])
    (Y : C(Lat p ι, Lat p ι × Lat p ι)) (g : LocallyConstant (Lat p ι) ℂ_[p]) (R : ℝ),
    (∀ v ∈ S, v ∈ U2 p) → aeval Φ (∏ v ∈ S, (X - C v)) = 0 → u ∈ S → u' ∈ S →
    ‖u - u'‖ = (p : ℝ) ^ (-(K : ℤ)) → 2 ≤ κ → κ ≤ K →
    (∀ x, s (Φ x) = u * s x) → (∀ x, s' (Φ x) = u' * s' x) →
    (∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) →
    (∀ h, ρ h * Φ = Φ * ρ h) → (∀ h x, s (ρ h x) = s x) → (∀ h x, s' (ρ h x) = s' x) →
    (∀ h, Inv p μ (ρ h)) →
    (∀ h x, s' x ∈ U2 p → aeval Φ ((X - C u) * (X - C u')) x = 0 → ρ h x = x → h = 1) →
    HasOrderTwoGrowth p μ → FT p μ 1 → Rat p μ → Inv p μ Φ → Sc p μ →
    (∀ x, s' x ∈ U2 p →
      s x • (Y x).1 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u)) x ∧
      s' x • (Y x).2 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u')) x) →
    ‖γ - 1‖ ≤ InvPrimePow₂ p κ →
    IsInd p g {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K} →
    0 ≤ R → BddInd p (push p (res p μ g) Y) R →
    ‖μ g‖ ≤ R * ‖((Nat.card G : ℕ) : ℚ_[p])‖

end
end AbsoluteGrothendieck.SecondMomentDistributions
