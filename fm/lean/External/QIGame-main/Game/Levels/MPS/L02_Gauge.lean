import Game.Levels.MPS.L01_Rotate

World "MPS"
Level 2
Title "A change of gauge"

Introduction "
Let $T$ be an invertible matrix with inverse $T'$, and replace every matrix $A_s$ by
$B_s = T A_s T'$. In a product along a chain each $T'$ meets the $T$ of the next
site and they cancel. Only the $T$ at the left end and the $T'$ at the right end remain.

The assumption `hB` holds for every `s`; `rw [hB]` uses it like any other equation.
"

namespace QI

/-- Under a change of gauge the ordered product is conjugated as a whole. -/
Statement gauge_wprod {d D : Nat} (A B : Fin d → Mat D) (T T' : Mat D) (h1 : T * T' = 1) (h2 : T' * T = 1)
    (hB : ∀ s, B s = T * A s * T') (w : List (Fin d)) :
    wprod B w = T * wprod A w * T' := by
  Hint (hidden := true) "Induction on the chain `w`, as in Induction World. Call the first site `s` and the hypothesis `ih`."
  Hint (hidden := true) "Type `induction w with s w ih`."
  induction w with s w ih
  rw [wprod_nil, wprod_nil]
  tidy
  rw [h1]
  rw [wprod_cons, wprod_cons, ih, hB]
  Hint "The left side is `T * A s * T' * (T * wprod A w * T')`. Bring `T'` next to `T` by naming the factors: `mul_assoc` with `(T * A s)` as its first factor, in brackets because it is a product, then `← mul_assoc` with `T'`, twice."
  rw [mul_assoc (T * A s), ← mul_assoc T', ← mul_assoc T']
  rw [h2, one_mul]
  Hint "Only brackets differ. Move them to the left, then one back, naming `T` as its first factor."
  rw [← mul_assoc, mul_assoc T]

end QI

Conclusion "The inner factors cancelled in pairs. This is why the matrices of a matrix product state are not unique."

NewTheorem QI.amp_rotate

open QI
