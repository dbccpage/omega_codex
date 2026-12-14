import Game.Levels.Logic

World "TwoQubit"
Level 1
Title "Two sites"

Introduction "
Two qubits are described by tensor products. The operator $A \\otimes B$ acts with $A$ on the
first qubit and with $B$ on the second. You will rarely need
to type the symbol; if you do, it is `\\otimes`.

One rule is central to this world, the **mixed-product rule**, $(A \\otimes B)(C \\otimes D) = AC \\otimes BD$:

`kron_mul : (A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)`

Operators multiply site by site.

This level also hands you a tool. Since Pauli World you have removed factors `1` and double
minus signs by hand, with `mul_one`, `one_mul` and `neg_neg`. From here on the tactic `tidy`
does such routine steps wherever they stand in the goal, and nothing else. In later worlds
it also removes zeros. A rule that is in your list stays there, and you may still use it
by hand.
"

namespace QI

/-- $X$ on the first qubit followed by nothing, after $Z$ on the second, is $X \otimes Z$. -/
Statement : (X ⊗ 1) * (1 ⊗ Z) = X ⊗ Z := by
  Hint "Rewrite with the mixed-product rule `kron_mul`."
  Hint (hidden := true) "Type `rw [kron_mul]`."
  rw [kron_mul]
  Hint "Each site now carries a product with the identity, `X * 1` and `1 * Z`. Removing them is routine. Type `tidy`."
  tidy

end QI

Conclusion "
In the other order, $(1 \\otimes Z)(X \\otimes 1)$, the same two steps give $X \\otimes Z$ again. Neither
calculation used anything special about $X$ or $Z$. So an operator on the first qubit
commutes with an operator on the second, whatever the two operators are. In a tensor diagram, two boxes on parallel wires slide past each other.
"

NewTactic tidy
NewDefinition QI.kron
NewTheorem QI.kron_mul QI.syndrome

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
