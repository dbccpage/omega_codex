import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
open Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PlanarPushforwardMeanBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (S : Finset ℤ_[p]) (u u' : ℤ_[p]) (K κ : ℕ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (γ : ℤ_[p])
    (Y : C(Lat p ι, Lat p ι × Lat p ι)) (g : LocallyConstant (Lat p ι) ℂ_[p]),
    (∀ v ∈ S, v ∈ U2 p) → aeval Φ (∏ v ∈ S, (X - C v)) = 0 → u ∈ S → u' ∈ S →
    ‖u - u'‖ = (p : ℝ) ^ (-(K : ℤ)) → 2 ≤ κ → κ ≤ K →
    (∀ x, s (Φ x) = u * s x) → (∀ x, s' (Φ x) = u' * s' x) →
    (∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) →
    Inv p μ Φ → Sc p μ →
    (∀ x, s' x ∈ U2 p →
      s x • (Y x).1 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u)) x ∧
      s' x • (Y x).2 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u')) x) →
    ‖γ - 1‖ ≤ InvPrimePow₂ p κ →
    IsInd p g {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K} →
    FT p (res p μ g) ((p : ℝ) ^ (2 + K - κ)) →
    (∃ R₀ : ℝ, BddInd p (push p (res p μ g) Y) R₀) →
    ∀ (l l' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (h : LocallyConstant (ℤ_[p] × ℤ_[p]) ℂ_[p])
      (T : Set (ℤ_[p] × ℤ_[p])) (f : LocallyConstant (Lat p ι × Lat p ι) ℂ_[p]),
      IsInd p h T → (∀ y, f y = h (l y.1, l' y.2)) →
      ‖push p (res p μ g) Y f‖ ≤ (p : ℝ) ^ (3 + K - κ)

end
end AbsoluteGrothendieck.SecondMomentDistributions
