import Game.Levels.Pauli.L02_Rw

World "Pauli"
Level 3
Title "Where the brackets are"

Introduction "
A second fact, $Z^2 = 1$:

`Z_sq : Z * Z = 1`

The goal below contains $Z$ twice in a row, yet `rw [Z_sq]` fails. The reason is that Lean
reads `X * Z * Z` as `(X * Z) * Z`, and in that expression `Z * Z` does not occur.

The rule `mul_assoc : A * B * C = A * (B * C)` moves the brackets to the right.
"

namespace QI

/-- Two phase flips cancel, once the brackets are in the right place. -/
Statement : X * Z * Z = X := by
  Hint "Move the brackets with `mul_assoc`."
  Hint (hidden := true) "Type `rw [mul_assoc]`."
  rw [mul_assoc]
  Hint "Now `Z * Z` is visible. Use `Z_sq`."
  Hint (hidden := true) "Type `rw [Z_sq]`."
  rw [Z_sq]
  Hint "Finish with `mul_one : A * 1 = A`."
  Hint (hidden := true) "Type `rw [mul_one]`."
  rw [mul_one]

end QI

Conclusion "
You can combine several rewrites in one line: `rw [mul_assoc, Z_sq, mul_one]`.
"

NewTheorem QI.Z_sq QI.mul_assoc QI.mul_one

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
