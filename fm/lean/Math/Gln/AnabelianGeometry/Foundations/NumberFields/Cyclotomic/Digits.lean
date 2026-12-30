import Mathlib

namespace PadicSections
namespace G.FractionalPartDigit

def dig (l m n : ℕ) (η y : ZMod (l ^ n)) : ℕ := (η * y).val / l ^ (n - m)

end G.FractionalPartDigit

open G.FractionalPartDigit in
def ShiftChangesDigitOfOnePair : Prop :=
  ∀ (l m : ℕ), l.Prime → 1 ≤ m → ∃ N : ℕ, ∀ n, N ≤ n →
    ∃ y h : ZMod (l ^ n), ((y.val : ℤ) ≡ 1 [ZMOD (l ^ m : ℕ)]) ∧ ((h.val : ℤ) ≡ 0 [ZMOD (l ^ m : ℕ)]) ∧
      ∃ η₀ : ZMod (l ^ n), η₀ ^ (l - 1) = 1 ∧
        (∀ η : ZMod (l ^ n), η ^ (l - 1) = 1 →
          (dig l m n η (y + h) ≠ dig l m n η y ↔ (η = η₀ ∨ η = -η₀))) ∧
        (((dig l m n η₀ (y + h) : ℤ) - dig l m n η₀ y ≡ 1 [ZMOD (l ^ m : ℕ)]) ∨
          ((dig l m n η₀ (y + h) : ℤ) - dig l m n η₀ y ≡ -1 [ZMOD (l ^ m : ℕ)]))

end PadicSections
