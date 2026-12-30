import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Classical in
def LubinTatePeriods : Prop := ∀ (n : ℕ) (ζ : PadicAlgCl p), 0 < n → IsPrimitiveRoot ζ (p ^ n) →
  ∃ c : padicInertiaSubgroup p → PadicAlgCl p,
    ContinuousOn c {σ : padicInertiaSubgroup p | (σ : padicAbsGaloisGroup p) ζ = ζ} ∧
    (∀ σ : padicInertiaSubgroup p, c σ ∈ ℚ_[p]⟮ζ⟯ ∧ ‖c σ‖ = 1) ∧
    (∀ σ τ : padicInertiaSubgroup p, (σ : padicAbsGaloisGroup p) ζ = ζ → (τ : padicAbsGaloisGroup p) ζ = ζ → c (σ * τ) = c σ * c τ) ∧
    ∀ g : padicAbsGaloisGroup p, ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ ∀ σ : padicInertiaSubgroup p, (σ : padicAbsGaloisGroup p) ζ = ζ →
      σ • Ω = algebraMap (PadicAlgCl p) ℂ_[p] (g (c σ)) *
        (if g ζ = ζ then AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) else 1) * Ω

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
