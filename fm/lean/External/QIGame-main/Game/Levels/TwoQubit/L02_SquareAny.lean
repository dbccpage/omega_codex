import Game.Levels.TwoQubit.L01_MixedProduct

World "TwoQubit"
Level 2
Title "A square, for any operators"

Introduction "
This level is about any two operators $A$ and $B$ that square to one. What is known about
them stands above the goal as the assumptions `hA` and `hB`. As in Logic World, an
assumption that is an equation is used with `rw`, like a rule from your list.

You also need to know that the identity on two qubits is the tensor product of the
identities:

`one_kron_one : 1 ⊗ 1 = 1`
"

namespace QI

/-- If $A$ and $B$ square to one, so does $A \otimes B$. -/
Statement kron_sq (A B : Op) (hA : A * A = 1) (hB : B * B = 1) : (A ⊗ B) * (A ⊗ B) = 1 := by
  Hint "Multiply site by site with the mixed-product rule."
  rw [kron_mul]
  Hint "The first site carries `A * A` and the second `B * B`. Use `hA` and `hB` to replace the two squares by identities."
  rw [hA, hB]
  Hint "Finish with `one_kron_one`."
  Hint (hidden := true) "Type `rw [one_kron_one]`."
  rw [one_kron_one]

end QI

Conclusion "
You proved this once, for all $A$ and $B$. In the next level you use it.
"

NewTheorem QI.one_kron_one

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
