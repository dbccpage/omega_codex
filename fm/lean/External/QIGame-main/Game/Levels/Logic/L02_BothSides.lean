import Game.Levels.Logic.L01_At

World "Logic"
Level 2
Title "Doing the same to both sides"

Introduction "
From $XA = XB$ one concludes $A = B$ by multiplying both sides by $X$ from the left,
because $X^2 = 1$. In Lean you state the multiplied equation with `have`, prove it from
`h`, and then simplify it with `rw … at`.
"

namespace QI

/-- $X$ can be cancelled on the left. -/
Statement X_cancel (A B : Op) (h : X * A = X * B) : A = B := by
  Hint (strict := true) "State as a new fact `h2` what `h` gives when both sides are multiplied by `X` from the left. Keep brackets around `X * A` and `X * B`, so that `h` fits."
  Hint (strict := true) (hidden := true) "Type `have h2 : X * (X * A) = X * (X * B)`."
  have h2 : X * (X * A) = X * (X * B)
  Hint "This follows from `h` by rewriting."
  rw [h]
  Hint "You now have `h2`. Remove the two factors of `X` on each side of it: regroup both sides, then use `X_sq` and `one_mul`, all inside `h2`."
  rw [← mul_assoc, ← mul_assoc, X_sq, one_mul, one_mul] at h2
  Hint "`h2` is now the goal."
  exact h2

end QI

Conclusion "This is how one applies the same operation to both sides of an equation: state the new equation with `have`, and prove it by rewriting with the old one. The result is now your theorem `X_cancel`."

open QI
