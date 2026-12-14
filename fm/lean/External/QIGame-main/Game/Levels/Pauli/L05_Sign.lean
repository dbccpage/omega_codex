import Game.Levels.Pauli.L04_RwBack

World "Pauli"
Level 5
Title "Anticommutation"

Introduction "
The third fact relates the two operators, $XZ = -ZX$:

`X_mul_Z : X * Z = -(Z * X)`

The operators $X$ and $Z$ anticommute. Exchanging them costs a minus sign: a bit flip
followed by a phase flip is minus a phase flip followed by a bit flip.

To carry the sign out of a product you need `mul_neg : A * -B = -(A * B)`, or
`neg_mul : -A * B = -(A * B)` when the sign sits in the left factor.
"

namespace QI

/-- Conjugating $X$ by $Z$ flips its sign: $ZXZ = -X$. -/
Statement Z_X_Z : Z * X * Z = -X := by
  Hint "To use `X_mul_Z` the goal must contain `X * Z`. Move the brackets to the right first."
  rw [mul_assoc]
  Hint "Now exchange `X` and `Z` with `X_mul_Z`."
  Hint (hidden := true) "Type `rw [X_mul_Z]`."
  rw [X_mul_Z]
  Hint "The goal is `Z * -(Z * X) = -X`. Pull the sign out with `mul_neg`."
  Hint (hidden := true) "Type `rw [mul_neg]`."
  rw [mul_neg]
  Hint "Inside the minus sign you have `Z * (Z * X)`. Expose `Z * Z`."
  rw [← mul_assoc]
  Hint "Now `Z * Z` stands together. Replace it by `1` and remove that factor."
  rw [Z_sq, one_mul]

end QI

Conclusion "
You have proved your first reusable result. From the next level on it is among your facts as `Z_X_Z`,
and you may rewrite with it like any other.
"

NewTheorem QI.X_mul_Z QI.mul_neg QI.neg_mul

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
