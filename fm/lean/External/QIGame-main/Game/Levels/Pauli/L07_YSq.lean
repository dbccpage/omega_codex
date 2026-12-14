import Game.Levels.Pauli.L06_XY

World "Pauli"
Level 7
Title "Y squares to one"

Introduction "
$X$ and $Z$ square to the identity by the facts you were given. For $Y$ you have to prove it.

Two numbers appear this time. Collect them with

`smul_mul_smul_comm : (z • A) * (w • B) = (z * w) • (A * B)`

and then use $i^2 = -1$, which is `I_mul_I : I * I = -1`.

When a rule such as `mul_assoc` fits the goal in several places, you can say which factors
you mean. `rw [mul_assoc X Z]` rewrites a product that begins `X * Z * ...`, and
`rw [← mul_assoc Z]` regroups a product of the form `Z * (... * ...)`.
"

namespace QI

/-- $Y$ squares to the identity: $Y^2 = 1$. -/
Statement Y_sq : Y * Y = 1 := by
  Hint "Unfold `Y`, then collect the two numbers with `smul_mul_smul_comm`."
  Hint (hidden := true) "Type `rw [Y_def, smul_mul_smul_comm]`."
  Branch
    rw [Y_def]
    Hint "The next rule is `smul_mul_smul_comm`, the last of this step."
    Hint (hidden := true) "Type `rw [smul_mul_smul_comm]`."
    rw [smul_mul_smul_comm]
  rw [Y_def, smul_mul_smul_comm]
  Hint "Replace `I * I` using `I_mul_I`."
  Hint (hidden := true) "Type `rw [I_mul_I]`."
  rw [I_mul_I]
  Hint "The operator part is `X * Z * (X * Z)`. Bring it to the form `X * (Z * X * Z)`,
  so that `Z_X_Z` applies: `rw [mul_assoc X Z, ← mul_assoc Z]`. A bare `← mul_assoc`
  would undo the first step, which is why the second one names `Z`."
  Branch
    rw [mul_assoc X Z]
    Hint "The next rule is `← mul_assoc Z`, the last of this step."
    Hint (hidden := true) "Type `rw [← mul_assoc Z]`."
    rw [← mul_assoc Z]
  rw [mul_assoc X Z, ← mul_assoc Z]
  Hint "The bracket `Z * X * Z` is what you computed in level 5: `Z_X_Z`."
  rw [Z_X_Z]
  Hint "Now `X * -X`. Pull the sign out and use `X_sq`."
  rw [mul_neg, X_sq]
  Hint "The goal is `-1 • -1 = 1`. The rules `neg_smul`, `one_smul` and `neg_neg`
  dispose of the signs in that order."
  Hint (hidden := true) "Type `rw [neg_smul, one_smul, neg_neg]`."
  Branch
    rw [neg_smul]
    Hint "The next rule is `one_smul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [one_smul]`."
    rw [one_smul]
    Hint "The next rule is `neg_neg`, the last of this step."
    Hint (hidden := true) "Type `rw [neg_neg]`."
    rw [neg_neg]
  rw [neg_smul, one_smul, neg_neg]

end QI

Conclusion "
All three Pauli operators square to the identity, and you derived the third from the first two.
"

NewTheorem QI.smul_mul_smul_comm QI.I_mul_I QI.neg_smul QI.smul_neg QI.one_smul QI.neg_neg QI.X_mul_Y

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
