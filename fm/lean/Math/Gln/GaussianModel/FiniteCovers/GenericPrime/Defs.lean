import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations Isolation Set Real Filter
variable {Z : Flow} (S : Setting Z) (E : Subfield ℝ) [NumberField E]

structure IsStage (C n' n : ℕ) (d : ℝ) : Prop where
  two_le : 2 * n' ≤ n
  log_le : log n ^ C ≤ n'
  nonneg : 0 ≤ d
  few : ∃ D : ℕ, 0 < D ∧ log D ≤ √n' ∧ ∀ x ∈ Icc (1 : ℝ) (n ^ C),
    {q : Nat.Primes | (q : ℝ) ≤ x ∧ ∃ g ∈ S.values q, ¬(g ∈ E ∧ height E g ≤ √n' ∧ log (den (D * g)) ≤ d)}.ncard ≤ n * x ^ (1 / 4 : ℝ)

def Descends : Prop := ∃ C ≥ (2 : ℕ), ∃ ς > 0, ∀ c : Comb, C ≤ c.b → ∀ᶠ t : ℕ in atTop, ∀ (k : ℕ) (n : ℕ → ℕ) (d : ℕ → ℝ), n 0 = C * t →
  (∀ j < k, IsStage S E C (n j) (n (j + 1)) (d j)) → ∑ j ∈ Finset.range k, (d j / t) ^ (1 / 4 : ℝ) ≤ ς → ς ≤ S.strength c (.lead (2 ^ t)) (n k)

structure IsPush (p : Nat.Primes) (g : ℝ) (d j : ℕ) (r s : ℝ) : Prop where
  small : |s| ≤ 2 ^ ((p : ℝ) ^ 2 / 8)
  own : NearInt (exp (-p)) (s * g - ((d : ℝ) ^ (j + 1))⁻¹)
  others : ∃ T : Finset Nat.Primes, ∑ q ∈ T, log q / q ≤ 2 / log p ∧
    ∀ q ∉ T, |log q - log p| ≤ r → ∀ g' ∈ S.values q, ∃ m : ℤ, |s * g' - m / (d : ℝ) ^ j| ≤ exp (-p)

def Twisted : Prop := ∀ ς > 0, ∀ A : ℕ, ∀ᶠ L : ℕ in atTop, ∀ᶠ b in atTop, ∃ (c : Comb) (r : ℝ), c.b = b ∧ ∀ᶠ p : Nat.Primes in cofinite,
  ∀ g ∈ S.values p, ∀ d : ℕ, log p ≤ A * log d → log d ≤ log p ^ A → (∀ j < L, ∃ s, IsPush S p g d j r s) →
    S.strength c (.lead (2 ^ Nat.log 2 (d ^ L))) (p ^ 2) < ς

end FiniteCoverTheory.Generic
