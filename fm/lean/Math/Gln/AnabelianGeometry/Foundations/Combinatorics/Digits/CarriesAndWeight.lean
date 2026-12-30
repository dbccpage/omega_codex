import Mathlib

namespace PadicSections.G

def GenNoCarry (p a b : ℕ) : Prop :=
  (Nat.digits p a).sum + (Nat.digits p b).sum = (Nat.digits p (a + b)).sum

noncomputable def carryWeight (p a b : ℕ) : ℕ := by
  classical
  exact 1 + (if GenNoCarry p a b then 1 else 0) + (if a = 0 ∧ b = 0 then 1 else 0)

def CarryFreeDigitsUnitIsPower : Prop :=
  ∀ (p α k : ℕ), p.Prime → 1 ≤ α → Nat.Coprime k (p ^ α - 1) →
    (∀ a b, a < p ^ α - 1 → b < p ^ α - 1 → GenNoCarry p a b →
      GenNoCarry p (k * a % (p ^ α - 1)) (k * b % (p ^ α - 1))) →
    ∃ i < α, k % (p ^ α - 1) = p ^ i % (p ^ α - 1)

def DigitsWeightMovesByOne : Prop :=
  ∀ (p α k : ℕ), p.Prime → 1 ≤ α →
    (∀ i < α, k % (p ^ α - 1) = p ^ i % (p ^ α - 1) → k % (p ^ α - 1) = 1 % (p ^ α - 1)) →
    k % (p ^ α - 1) ≠ 1 % (p ^ α - 1) →
    ∃ a b, a < p ^ α - 1 ∧ b < p ^ α - 1 ∧
      (carryWeight p a b = carryWeight p (k * a % (p ^ α - 1)) (k * b % (p ^ α - 1)) + 1 ∨
        carryWeight p a b + 1 = carryWeight p (k * a % (p ^ α - 1)) (k * b % (p ^ α - 1)))

def RankSequencesExactStep : Prop :=
  ∀ (g d s t : ℕ) (r r' : ℕ → ℕ),
    (∀ m, r m ≤ g + m * s * d) → (∀ m, 1 ≤ m → r (m - 1) + s * d ≤ r m) →
    (∀ m, r' m ≤ g + m * t * d) → (∀ m, 1 ≤ m → r' (m - 1) + t * d ≤ r' m) →
    ∃ m, 1 ≤ m ∧ m ≤ 2 * g + 1 ∧ r m = r (m - 1) + s * d ∧ r' m = r' (m - 1) + t * d

def SeparatingProductIndicator : Prop :=
  ∀ (ι R : Type) [Fintype ι] [DecidableEq ι] [CommRing R] (o : ι) (J : ι → ι → R),
    (∀ k, k ≠ o → (J k o - J k k = 1 ∨ J k o - J k k = -1)) →
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      ∀ x, (∏ k ∈ Finset.univ.erase o, (J k x - J k k)) = if x = o then ε else 0

end PadicSections.G
