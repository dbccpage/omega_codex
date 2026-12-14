import Game.Levels.Logic.L07_And

World "Logic"
Level 8
Title "The inverse of a product"

Introduction "
An assumption of the form `P ∧ Q` holds two facts. `cases h with h1 h2` takes it apart
into `h1 : P` and `h2 : Q`. The names after `with` are yours to choose.

This level is about $n \\times n$ matrices for any $n$, written `Mat n`, so that you can use
its result in every later world. The type `Op` of single-qubit operators is `Mat 2`. $A$
and $B$ each square to one, as the Pauli operators do, so each is its own inverse. The
inverse of the product $AB$ is then the product in the opposite order, $BA$, which
undoes $AB$ on both sides.
"

namespace QI

/-- If $A$ and $B$ each square to one, then $BA$ is an inverse of $AB$ on both sides. -/
Statement inv_mul {n : Nat} (A B : Mat n) (h : A * A = 1 ∧ B * B = 1) :
    B * A * (A * B) = 1 ∧ A * B * (B * A) = 1 := by
  Branch
    constructor
    Hint "You split the goal first, so `h` is still one statement with \"and\". Take it apart to have its two halves."
    Hint (hidden := true) "Type `cases h with hA hB`."
    cases h with hA hB
    rw [mul_assoc, ← mul_assoc A]
    rw [hA, one_mul, hB]
    Hint "The two halves of `h` were assumptions of the first goal only. Here `h` is still in one piece: take it apart again."
    Hint (hidden := true) "Type `cases h with hA hB`."
    cases h with hA hB
  Hint "Take the assumption apart: `cases h with hA hB`."
  cases h with hA hB
  constructor
  Hint "Bring the two equal factors in the middle, `{A}` and `{A}`, together: regroup with `mul_assoc`, then move one bracket back. For the second step name `{A}` as the first factor, which tells `rw` which bracket to move."
  rw [mul_assoc, ← mul_assoc A]
  rw [hA, one_mul, hB]
  rw [mul_assoc, ← mul_assoc B]
  rw [hB, one_mul, hA]

end QI

Conclusion "The reversal of the order is the reason a quantum circuit is undone by applying the inverse gates in reverse. In this level each of the two gates is its own inverse, so $AB$ is undone by $BA$."

NewTactic cases
NewTheorem QI.H_swap

open QI
