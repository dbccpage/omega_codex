import Game.Levels.Pauli.L01_Rfl

World "Pauli"
Level 2
Title "Rewriting"

Introduction "
You now receive your first fact about the Pauli operators, $X^2 = 1$: flipping a bit twice
does nothing. In Lean it has a name and reads

`X_sq : X * X = 1`
 The tactic `rw [X_sq]` finds `X * X` in the goal
and replaces it by `1`.

Your facts are listed on the right. Click one to read its statement.
"

namespace QI

/-- Two bit flips cancel: $X^2 Z = Z$. -/
Statement : X * X * Z = Z := by
  Hint "The goal contains `X * X`. Replace it with `rw [X_sq]`."
  rw [X_sq]
  Hint "The goal is now `1 * Z = Z`. The rule `one_mul` says `1 * A = A`. Rewrite with it in the same way."
  Hint (hidden := true) "Type `rw [one_mul]`."
  rw [one_mul]

end QI

Conclusion "
After the last rewrite both sides read `Z`, and `rw` closed the goal by itself:
it tries `rfl` when its rewrites are done.
"

NewTactic rw
NewTheorem QI.X_sq QI.one_mul

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
