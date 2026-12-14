import Game.Levels.Pauli.L05_Sign

World "Pauli"
Level 6
Title "The third Pauli operator"

Introduction "
The operator $Y$ is defined from the other two, $Y = i\\,XZ$:

`Y_def : Y = I • (X * Z)`

Here `I` is the imaginary unit $i$ and `•` is multiplication of an operator by a number.
For this goal, begin by replacing `Y` by its definition, `Y_def`.
If you ever need to type the dot yourself, it is `\\smul`.

A number can be moved out of a product: `mul_smul_comm : A * (z • B) = z • (A * B)`.
"

namespace QI

/-- The product of $X$ and $Y$ is $iZ$. -/
Statement X_mul_Y : X * Y = I • Z := by
  Hint "Unfold `Y` with its definition, `Y_def`."
  Hint (hidden := true) "Type `rw [Y_def]`."
  rw [Y_def]
  Hint "Move the number to the front with `mul_smul_comm`."
  Hint (hidden := true) "Type `rw [mul_smul_comm]`."
  rw [mul_smul_comm]
  Hint "What remains inside is `X * (X * Z)`, which you simplified in level 4."
  rw [← mul_assoc, X_sq, one_mul]

end QI

Conclusion "
The same computation gives the other products of two different Pauli operators,
each equal to the third up to a factor of $i$ or $-i$.
"

NewDefinition QI.Y
NewTheorem QI.Y_def QI.mul_smul_comm QI.Z_X_Z

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
