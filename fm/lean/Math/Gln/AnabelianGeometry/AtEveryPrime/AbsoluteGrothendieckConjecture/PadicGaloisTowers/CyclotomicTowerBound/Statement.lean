import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable (p : ℕ) [Fact (Nat.Prime p)]

def twistedOperatorLowerBoundAtEveryPrime : Prop :=
  2 ≤ p → ∀ ζ : ℕ → ℂ_[p], (∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) → (∀ j, ζ (j + 1) ^ p = ζ j) →
    isCyclotomicPowerBasisTower p ζ →
    ∀ n m : ℕ, 2 ≤ n → n ≤ m → ∀ γ : padicInertiaSubgroup p,
      ‖(inertiaCyclotomicChar p γ : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(n : ℤ)) →
      ∀ t ∈ completedMaxUnramifiedAdjoin p (ζ m),
        ‖t‖ ≤ (p : ℝ) ^ (n + 3) *
          ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) * (γ • t) - t‖

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
