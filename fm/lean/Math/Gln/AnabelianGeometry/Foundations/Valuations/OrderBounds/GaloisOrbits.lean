import Mathlib

namespace PadicSections

def OrderCongruenceOnOrbits : Prop :=
  ∀ (p a : ℕ), p.Prime → 1 ≤ a → ∀ (ι : Type) [DecidableEq ι] (o : ι → ℤ) (χ : ℕ) (deg : ι → ℕ) (orb : ι → Finset ι),
    (∀ z, z ∈ orb z ∧ (orb z).card = deg z ∧ ∀ z' ∈ orb z, ((p : ℤ) ^ a - 1) ∣ 2 * o z' - 2 * o z) →
    (∀ (i : ℕ) (T : Finset ι),
      ∑ z ∈ T, Int.fract ((p : ℚ) ^ i * (2 * (o z : ℚ)) / ((p : ℚ) ^ a - 1)) ≤ χ) →
    ∀ z, p * χ < deg z → ((p : ℤ) ^ a - 1) ∣ 2 * o z

end PadicSections
