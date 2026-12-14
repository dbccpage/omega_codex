import Game.Levels.Circuit.L03_Square

World "Circuit"
Level 3
Title "A bit flip spreads"

Introduction "
What happens to a bit flip on the control when it meets a controlled-NOT? The flip changes
whether the target gets flipped, so behind the gate the target is flipped as well.

$X$ exchanges the two projectors, $XP_0 = P_1X$ and $XP_1 = P_0X$:

`X_mul_P0 : X * P0 = P1 * X` and `X_mul_P1 : X * P1 = P0 * X`.

Read the statement from right to left: on the left side $X \\otimes 1$ acts before the gate, on
the right side $X \\otimes X$ acts after it.
"

namespace QI

/-- A bit flip on the control before the gate is a bit flip on both qubits after it. -/
Statement CNOT_X : CNOT * (X ⊗ 1) = (X ⊗ X) * CNOT := by
  rw [CNOT_def, add_mul, mul_add]
  rw [kron_mul, kron_mul, kron_mul, kron_mul]
  Hint "On the right side, move `X` past the projectors, and simplify `X * X`."
  Hint (hidden := true) "Type `rw [X_mul_P0, X_mul_P1, X_sq]`."
  Branch
    rw [X_mul_P0]
    Hint "The next rule is `X_mul_P1`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [X_mul_P1]`."
    rw [X_mul_P1]
    Hint "The next rule is `X_sq`, the last of this step."
    Hint (hidden := true) "Type `rw [X_sq]`."
    rw [X_sq]
  rw [X_mul_P0, X_mul_P1, X_sq]
  tidy
  Hint (hidden := true) "Both sides have the same two terms in opposite order, so the goal is a case of the rule `add_comm : A + B = B + A`. A rule that holds for any `A` and `B` can be applied: `apply add_comm` lets Lean find `A` and `B`. The rule has no conditions, so nothing is left to prove."
  apply add_comm

end QI

Conclusion "
In the language of measurements: measuring $X$ on the control after the gate is the same as measuring $X \\otimes X$ before it. The reading works in both directions because the gate is Hermitian and its own inverse.

A phase flip spreads in the other direction, from the target to the control. The same computation with $Z$ on the target, with one minus sign on each side (from $XZ = -ZX$ and from $ZP_1 = -P_1$), gives $\\operatorname{CNOT}\\,(1 \\otimes Z) = (Z \\otimes Z)\\,\\operatorname{CNOT}$: a $Z$ on the target before the gate is a $Z$ on both qubits after it. The control is not only a control. (This identity is stated here without proof and is not in your list.)
"

NewTheorem QI.X_mul_P0 QI.X_mul_P1 QI.CNOT_sq

open QI
