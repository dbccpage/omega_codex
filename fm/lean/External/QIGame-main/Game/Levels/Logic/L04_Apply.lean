import Game.Levels.Logic.L03_Intro

World "Logic"
Level 4
Title "Using an implication"

Introduction "
`X_cancel` says: if $XA = XB$ then $A = B$. When your goal is `A = B` for some `A`
and `B`, the tactic `apply X_cancel` replaces it by what `X_cancel` needs, here
`X * A = X * B`. You reason backwards from the goal.
"

namespace QI

/-- An operator unchanged by conjugation with $X$ commutes with $X$. -/
Statement comm_of_conj (A : Op) (h : X * A * X = A) : X * A = A * X := by
  Hint "The goal is an equation between `X * A` and `A * X`. Reduce it with `apply X_cancel`."
  apply X_cancel
  Hint "The left side is `X * (X * A)`. Simplify it as in Pauli World."
  rw [← mul_assoc, X_sq, one_mul]
  Hint "The right side is `X * (A * X)`, which is the left side of `h` up to brackets."
  rw [← mul_assoc, h]

end QI

Conclusion "`apply` works with every theorem of the form \"if … then …\", including the ones you prove yourself."

NewTactic apply
NewTheorem QI.comm_sq

open QI
