import Mathlib
namespace PadicSections
def BoundedCoefficientPowerSumLemma : Prop :=
  ∀ (q n g A s : ℕ) (a : Fin (s + 1) → ℤ) (e : Fin (s + 1) → ℕ), 2 ≤ q →
    (∀ j, a j ≠ 0 ∧ |a j| ≤ A) → 2 * A + 1 < q ^ g →
    (∀ j : Fin (s + 1), ∀ j' : Fin (s + 1), j < j' → e j + g ≤ e j') →
    e (Fin.last s) + g ≤ n →
    ¬ ((q : ℤ) ^ n - 1 ∣ ∑ j, a j * (q : ℤ) ^ (e j))
end PadicSections
