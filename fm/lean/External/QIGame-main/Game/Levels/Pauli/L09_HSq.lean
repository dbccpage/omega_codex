import Game.Levels.Pauli.L08_Sum

World "Pauli"
Level 9
Title "The Hadamard operator"

Introduction "
The Hadamard operator is the normalised sum of $X$ and $Z$, $H = \\frac{1}{\\sqrt{2}}(X + Z)$:

`H_def : H = c • (X + Z)`

where `c` is the number $1/\\sqrt{2}$. All you need to know about `c` is $2c^2 = 1$, in the form

`c_norm : c * c * 2 = 1`.

Two numbers in a row are combined by `smul_smul : z • w • A = (z * w) • A`.
"

namespace QI

/-- The Hadamard operator squares to the identity: $H^2 = 1$. -/
Statement H_sq : H * H = 1 := by
  Hint "Unfold `H` and collect the two factors of `c`, as you did for `Y`."
  rw [H_def, smul_mul_smul_comm]
  Hint "The operator part is the result of the previous level, `X_add_Z_sq`."
  rw [X_add_Z_sq]
  Hint "Combine the numbers with `smul_smul`, then use `c_norm`."
  Hint (hidden := true) "Type `rw [smul_smul, c_norm]`."
  Branch
    rw [smul_smul]
    Hint "The next rule is `c_norm`, the last of this step."
    Hint (hidden := true) "Type `rw [c_norm]`."
    rw [c_norm]
  rw [smul_smul, c_norm]
  Hint "The number in front is now `1`. Remove it with `one_smul`."
  rw [one_smul]

end QI

Conclusion "
Like the Pauli operators, $H$ is its own inverse.
"

NewDefinition QI.H QI.c
NewTheorem QI.H_def QI.c_norm QI.smul_smul QI.X_add_Z_sq

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
