import Game.Levels.Circuit.L07_UndoTwo

World "Circuit"
Level 7
Title "The circuit run backwards"

Introduction "
In this level you define the inverse of the circuit $\\operatorname{CNOT}\\,(H \\otimes 1)$: an operator together
with the proofs that it undoes the circuit on both sides. You met this kind of level in
Logic World: `use` proposes the operator, and Lean looks for the two proofs among your
assumptions.

The last level proved both equations:

`bell_undo : (H ⊗ 1) * CNOT * (CNOT * (H ⊗ 1)) = 1 ∧ CNOT * (H ⊗ 1) * ((H ⊗ 1) * CNOT) = 1`

That is a theorem in your list, not an assumption above the goal, so first put its two
halves among your assumptions. `cases` accepts the name of a theorem just as it accepts an
assumption. The goal stays as it is, and `bell_undo` stays in your list.

You may also begin with `use`. Lean then asks for the two equations one after the other.
"

namespace QI

noncomputable section

/-- An inverse of the circuit that prepares the Bell state. -/
Statement bellInv : Inverse (CNOT * (H ⊗ 1)) := by
  Branch
    use (H ⊗ 1) * CNOT
    Hint (strict := true) "You proposed the operator first, so Lean asks for the two equations. Level 6 holds both. Take it apart: `cases bell_undo with h1 h2`."
    cases bell_undo with h1 h2
    Hint (hidden := true) "The first equation is `h1`. Hand it over. Type `exact h1`."
    exact h1
    Hint (strict := true) "The second equation. Assumptions made in the first goal do not carry over, so take level 6 apart here, again into `h1` and `h2`."
    Hint (strict := true) (hidden := true) "Type `cases bell_undo with h1 h2`."
    cases bell_undo with h1 h2
    Hint (hidden := true) "The second equation is `h2`. Type `exact h2`."
    exact h2
  Hint (strict := true) "Take the result of level 6 apart into its two equations: `cases bell_undo with h1 h2`."
  cases bell_undo with h1 h2
  Hint "Both equations are among your assumptions. Propose the same gates in the opposite order, with `use`. Lean finds the two proofs itself."
  Hint (hidden := true) "Type `use (H ⊗ 1) * CNOT`."
  use (H ⊗ 1) * CNOT

end

end QI

Conclusion "Running this inverse circuit and then measuring both qubits in the computational basis is a measurement in the Bell basis: the circuit sends the four basis states to the four Bell states, so its inverse sends them back."

NewTheorem QI.bell_undo

open QI
