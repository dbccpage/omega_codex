import Mathlib

namespace PadicSections

def OrderSumZeroInequality : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S Z : Finset ι) (o e C : ι → ℚ),
    Z ⊆ S →
    ∑ z ∈ S, o z = 0 →
    (∀ z ∈ S \ Z, -C z ≤ o z) →
    (∀ z ∈ Z, 0 ≤ o z ∧ ∃ k : ℤ, o z = e z + k) →
    ∑ z ∈ Z, Int.fract (e z) ≤ ∑ z ∈ S \ Z, C z

end PadicSections
