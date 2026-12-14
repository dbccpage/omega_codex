import Game.Levels.Pauli.L09_HSq

World "Pauli"
Level 10
Title "Hadamard exchanges X and Z"

Introduction "
The closing level of this world: conjugating $X$ by $H$ gives $Z$, that is $HXH = Z$. The Hadamard operator
changes between the two bases in which $X$ and $Z$ are diagonal.

The proof has two steps. First show that $H$ can be moved through $X$ if $X$ is turned
into $Z$, that is $HX = ZH$. Then use $H^2 = 1$.

To prove an intermediate fact, write

`have h : H * X = Z * H`

The goal changes to that fact. Prove it as usual. When it is done, the original goal
returns and `h` is listed among your assumptions, ready for `rw [h]`.

You will need `smul_mul_assoc : (z • A) * B = z • (A * B)` and `add_comm : A + B = B + A`.
"

namespace QI

/-- Conjugation by the Hadamard operator turns $X$ into $Z$: $HXH = Z$. -/
Statement H_X_H : H * X * H = Z := by
  Hint (strict := true) "Start with `have h : H * X = Z * H`."
  have h : H * X = Z * H
  Hint (hidden := true) "Unfold `H` on both sides and bring the number `c` to the front of each side."
  rw [H_def, smul_mul_assoc, mul_smul_comm]
  rw [add_mul, mul_add, X_sq, Z_sq]
  Hint (hidden := true) "The two sides differ only in the order of the terms."
  rw [add_comm]
  Hint (hidden := true) "Use `h`, then let the two factors of `H` meet."
  rw [h, mul_assoc, H_sq, mul_one]

end QI

Conclusion "
You have derived these identities from three relations between $X$ and $Z$, the
normalisation of `c`, and the definitions of $Y$ and $H$, without computing a matrix entry. Logic World comes next: assumptions, implications and statements about every state. After it, in Two-Qubit World, the same operators act on two qubits.
"

NewTactic «have»
NewTheorem QI.smul_mul_assoc QI.add_comm QI.H_sq

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
