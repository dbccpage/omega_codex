import Mathlib

namespace PadicSections
namespace G

def ValueGroupRootExtraction : Prop :=
  ∀ (A : Type) [Field A] (W : ValuationSubring A) (r : ℕ), 2 ≤ r → ∀ (y s : A), y ≠ 0 → s ≠ 0 →
    ∀ (M N : ℕ) (k : ℤ), 1 ≤ N → N ≤ M → W.valuation y ^ N = (W.valuation s ^ (r ^ M)) ^ k →
      ∃ n : ℕ, ¬ r ∣ n ∧ ∃ c : ℤ, W.valuation (y ^ n * s ^ c) = 1

end G
end PadicSections
