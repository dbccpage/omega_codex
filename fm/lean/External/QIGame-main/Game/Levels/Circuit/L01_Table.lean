import Game.Levels.TwoQubit

World "Circuit"
Level 1
Title "The controlled-NOT gate"

Introduction "
$P_0$ and $P_1$ are the projectors onto the basis states $|0\\rangle$ and $|1\\rangle$:

`P0_ket0 : P0 *ᵥ ket0 = ket0` and `P0_ket1 : P0 *ᵥ ket1 = 0`

`P1_ket0 : P1 *ᵥ ket0 = 0` and `P1_ket1 : P1 *ᵥ ket1 = ket1`

The controlled-NOT gate looks at the first qubit, the control. If it is $|0\\rangle$ nothing
happens. If it is $|1\\rangle$ the second qubit, the target, is flipped, $\\operatorname{CNOT} = P_0 \\otimes 1 + P_1 \\otimes X$:

`CNOT_def : CNOT = P0 ⊗ 1 + P1 ⊗ X`

A sum of operators acts term by term, `add_mulVec : (A + B) *ᵥ ψ = A *ᵥ ψ + B *ᵥ ψ`, and a
tensor product with the zero state is zero, `zero_kprod : 0 ⊗ᵥ v = 0`. The tool `tidy` of
Two-Qubit World knows this rule too.

This level has two halves, one for each state of the control. In each half one term
of the gate vanishes. By hand you would remove it with `add_zero : ψ + 0 = ψ` when the
control is $|0\\rangle$, and with `zero_add : 0 + ψ = ψ` when it is $|1\\rangle$; `tidy` knows both.

When reading a goal, note that `*ᵥ` binds more tightly than `⊗ᵥ`: Lean writes
`P0 *ᵥ ket0 ⊗ᵥ 1 *ᵥ v` for `(P0 *ᵥ ket0) ⊗ᵥ (1 *ᵥ v)`.
"

namespace QI

/-- With the control in $|0\rangle$ the controlled-NOT does nothing, and with the control in $|1\rangle$ it flips the target. -/
Statement CNOT_table (v : Ket) :
    CNOT *ᵥ (ket0 ⊗ᵥ v) = ket0 ⊗ᵥ v ∧ CNOT *ᵥ (ket1 ⊗ᵥ v) = ket1 ⊗ᵥ (X *ᵥ v) := by
  Hint "The goal is two statements joined by \"and\". Split it with `constructor`."
  constructor
  Hint "The control is off. Unfold the gate with `CNOT_def` and let its two terms act with `add_mulVec`."
  Hint (hidden := true) "Type `rw [CNOT_def, add_mulVec]`."
  Branch
    rw [CNOT_def]
    Hint "The next rule is `add_mulVec`, the last of this step."
    Hint (hidden := true) "Type `rw [add_mulVec]`."
    rw [add_mulVec]
  rw [CNOT_def, add_mulVec]
  Hint "Each term is a tensor product acting on a tensor product. Use `kron_mulVec` twice."
  rw [kron_mulVec, kron_mulVec]
  Hint "Now the projectors act on `ket0`."
  Hint (hidden := true) "Type `rw [P0_ket0, P1_ket0]`."
  Branch
    rw [P0_ket0]
    Hint "The next rule is `P1_ket0`, the last of this step."
    Hint (hidden := true) "Type `rw [P1_ket0]`."
    rw [P1_ket0]
  rw [P0_ket0, P1_ket0]
  Hint "What is left is routine: `1` acting on `v`, a tensor product with the zero state, and a sum with zero."
  tidy
  Hint "The control is on. Begin as in the first half."
  rw [CNOT_def, add_mulVec, kron_mulVec, kron_mulVec]
  Hint "The projectors act on `ket1`."
  Hint (hidden := true) "Type `rw [P0_ket1, P1_ket1]`."
  Branch
    rw [P0_ket1]
    Hint "The next rule is `P1_ket1`, the last of this step."
    Hint (hidden := true) "Type `rw [P1_ket1]`."
    rw [P1_ket1]
  rw [P0_ket1, P1_ket1]
  Hint "The first term is `0 ⊗ᵥ …`. The rest is routine."
  tidy

/-- With the control in `|0⟩` the controlled-NOT does nothing. -/
theorem CNOT_ket0 (v : Ket) : CNOT *ᵥ (ket0 ⊗ᵥ v) = ket0 ⊗ᵥ v := (CNOT_table v).1
/-- With the control in `|1⟩` the controlled-NOT flips the target. -/
theorem CNOT_ket1 (v : Ket) : CNOT *ᵥ (ket1 ⊗ᵥ v) = ket1 ⊗ᵥ (X *ᵥ v) := (CNOT_table v).2

end QI

Conclusion "The two halves are the truth table of the gate. They hold for every state $v$ of the target, and because the gate is linear they determine what it does to every state. From the next level on each half is a rule in your list."

NewDefinition QI.P0 QI.P1 QI.CNOT
NewTheorem QI.CNOT_def QI.P0_ket0 QI.P0_ket1 QI.P1_ket0 QI.P1_ket1 QI.add_mulVec QI.zero_kprod QI.add_zero QI.zero_add

open QI
