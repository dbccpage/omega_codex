import Mathlib

namespace PadicSections
namespace G

def ExistsPrimeOrderOfEqPrimePow : Prop :=
  ∀ p r₀ k : ℕ, 2 ≤ p → r₀.Prime → 2 ≤ k → ∃ r : ℕ, r.Prime ∧ orderOf (p : ZMod r) = r₀ ^ k

end G
end PadicSections
