import Mathlib

namespace PadicSections

def RootOfUnityTraceZero : Prop :=
  ∀ (l m j : ℕ), l.Prime → 1 ≤ m → (l = 2 → 2 ≤ m) → m < j →
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ζ : K),
      (∃ z : k, IsPrimitiveRoot z (l ^ m)) →
      (∀ z : k, ¬ IsPrimitiveRoot z (l ^ (m + 1))) →
      IsPrimitiveRoot ζ (l ^ j) →
      Algebra.trace k (IntermediateField.adjoin k {ζ})
        ⟨ζ, IntermediateField.mem_adjoin_simple_self k ζ⟩ = 0

end PadicSections
