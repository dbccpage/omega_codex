import Mathlib

namespace Five

open Height
section Places
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def Unram : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end Places

end Five
