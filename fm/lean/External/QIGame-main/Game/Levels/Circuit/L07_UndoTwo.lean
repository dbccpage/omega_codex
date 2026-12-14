import Game.Levels.Circuit.L06_BellPrep

World "Circuit"
Level 6
Title "Undoing two gates"

Introduction "
To undo a circuit you undo its gates in the opposite order, last gate first. The circuit of
level 5 is the operator $\\operatorname{CNOT}\\,(H \\otimes 1)$, in which the Hadamard acts first. Both gates are
their own inverses, so the circuit is undone by $(H \\otimes 1)\\,\\operatorname{CNOT}$. An inverse needs two
equations, one for each side, and this level proves both.

Nothing has to be computed. You proved the general statement in Logic World,

`inv_mul : A * A = 1 ∧ B * B = 1 → B * A * (A * B) = 1 ∧ A * B * (B * A) = 1`

and you own the facts it asks for:

`CNOT_sq : CNOT * CNOT = 1` from level 2,

`kron_sq : A * A = 1 → B * B = 1 → (A ⊗ B) * (A ⊗ B) = 1` from Two-Qubit World,

`H_sq : H * H = 1` from Pauli World.

As in Two-Qubit World, `apply` replaces the goal by what the rule asks for, and `exact`
hands over a fact. When several goals are open, you work on the first.
"

namespace QI

/-- The circuit that prepares the Bell state is undone, on both sides, by its gates in the opposite order. -/
Statement bell_undo : (H ⊗ 1) * CNOT * (CNOT * (H ⊗ 1)) = 1 ∧
    CNOT * (H ⊗ 1) * ((H ⊗ 1) * CNOT) = 1 := by
  Hint "The goal is the conclusion of `inv_mul`, with `CNOT` for `A` and `H ⊗ 1` for `B`. Apply that theorem."
  Hint (hidden := true) "Type `apply inv_mul`."
  apply inv_mul
  constructor
  Hint (hidden := true) "The controlled-NOT squares to one. That is level 2. Type `exact CNOT_sq`."
  exact CNOT_sq
  Hint "`H ⊗ 1` squares to one. A tensor product squares to one when both factors do: that is `kron_sq`. Apply it."
  Hint (hidden := true) "Type `apply kron_sq`."
  apply kron_sq
  exact H_sq
  tidy

end QI

Conclusion "Both equations are now one result, `bell_undo`. The general statement was proved once, in Logic World, and it serves for every pair of gates of this kind."

NewTheorem QI.bell_prep

open QI
