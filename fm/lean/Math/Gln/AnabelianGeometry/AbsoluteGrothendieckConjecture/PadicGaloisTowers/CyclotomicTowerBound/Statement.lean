import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable (p : ℕ) [Fact (Nat.Prime p)]

def completedMaxUnramifiedAdjoin (z : ℂ_[p]) : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  IntermediateField.adjoin (completedMaxUnramified p) {z}

def isCyclotomicPowerBasisTower (ζ : ℕ → ℂ_[p]) : Prop :=
  ∀ j m : ℕ, 1 ≤ j → j ≤ m →
    (∀ c : Fin (p ^ (m - j)) → ℂ_[p], (∀ i, c i ∈ completedMaxUnramifiedAdjoin p (ζ j)) →
      ∑ i, c i * ζ m ^ (i : ℕ) = 0 → ∀ i, c i = 0) ∧
    ∀ y ∈ completedMaxUnramifiedAdjoin p (ζ m), ∃ c : Fin (p ^ (m - j)) → ℂ_[p], (∀ i, c i ∈ completedMaxUnramifiedAdjoin p (ζ j)) ∧
      y = ∑ i, c i * ζ m ^ (i : ℕ) ∧ ∀ i, ‖c i‖ ≤ (p : ℝ) * ‖y‖

def twistedOperatorLowerBound : Prop :=
  p ≠ 2 → ∀ ζ : ℕ → ℂ_[p], (∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) → (∀ j, ζ (j + 1) ^ p = ζ j) →
    isCyclotomicPowerBasisTower p ζ →
    ∀ n m : ℕ, 1 ≤ n → n ≤ m → ∀ γ : padicInertiaSubgroup p,
      ‖(inertiaCyclotomicChar p γ : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(n : ℤ)) →
      ∀ t ∈ completedMaxUnramifiedAdjoin p (ζ m),
        ‖t‖ ≤ (p : ℝ) ^ (n + 3) *
          ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) * (γ • t) - t‖

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
