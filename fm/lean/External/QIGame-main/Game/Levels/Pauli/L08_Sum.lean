import Game.Levels.Pauli.L07_YSq

World "Pauli"
Level 8
Title "A sum of operators"

Introduction "
Operators can be added. Products distribute over sums:

`mul_add : A * (B + C) = A * B + A * C`

`add_mul : (A + B) * C = A * C + B * C`

After expanding a product and applying the Pauli relations you are often left with a sum
in which terms cancel. Move the brackets, cancel the cross terms, then rewrite twice the
identity as a sum:

`add_assoc : A + B + C = A + (B + C)`

`add_neg_cancel_left : A + (-A + B) = B`

`neg_add_cancel_left : -A + (A + B) = B`

`two_smul : (2 : ℂ) • A = A + A`
"

namespace QI

/-- The square of $X + Z$ is twice the identity, $(X + Z)^2 = 2$, because the cross terms cancel. -/
Statement X_add_Z_sq : (X + Z) * (X + Z) = (2 : ℂ) • 1 := by
  Hint "Expand the product: `mul_add` once, then `add_mul` for each of the two terms it produces."
  Hint (hidden := true) "Type `rw [mul_add, add_mul, add_mul]`."
  Branch
    rw [mul_add]
    Hint "The next rule is `add_mul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [add_mul]`."
    rw [add_mul]
    Hint "The next rule is `add_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [add_mul]`."
    rw [add_mul]
  rw [mul_add, add_mul, add_mul]
  Hint "Four terms. Simplify the two squares, and turn `X * Z` into `-(Z * X)`."
  rw [X_sq, Z_sq, X_mul_Z]
  Hint "The cross terms `Z * X` and `-(Z * X)` are separated by a bracket: Lean reads
  `1 + Z * X + (-(Z * X) + 1)` as `(1 + Z * X) + (-(Z * X) + 1)`. Move the bracket with `add_assoc`."
  Hint (hidden := true) "Type `rw [add_assoc]`."
  rw [add_assoc]
  Hint "Now `Z * X + (-(Z * X) + 1)` has the shape of `add_neg_cancel_left`."
  Hint (hidden := true) "Type `rw [add_neg_cancel_left]`."
  rw [add_neg_cancel_left]
  Hint "What remains on the left is `1 + 1`. Write the right side the same way with `two_smul`."
  Hint (hidden := true) "Type `rw [two_smul]`."
  rw [two_smul]

end QI

Conclusion "
The cross terms $XZ + ZX$ cancelled because $X$ and $Z$ anticommute. For commuting operators
they would have added.
"

NewTheorem QI.mul_add QI.add_mul QI.add_assoc QI.add_neg_cancel_left QI.neg_add_cancel_left QI.two_smul QI.Y_sq

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
