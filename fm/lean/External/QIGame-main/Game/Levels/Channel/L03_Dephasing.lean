import Game.Levels.Channel.L02_Kraus

World "Channel"
Level 3
Title "Dephasing"

Introduction "
Take one qubit. $P_0$ and $P_1$ are the projectors onto the basis states $|0\\rangle$ and $|1\\rangle$. As
$2 \\times 2$ matrices, $P_0$ has a single entry $1$ in the upper left corner and $P_1$ a single
entry $1$ in the lower right corner; in bra-ket notation they are $|0\\rangle\\langle 0|$ and $|1\\rangle\\langle 1|$.
Dephasing is the map $\\rho \\mapsto P_0\\rho P_0 + P_1\\rho P_1$:

`dephase_def : dephase ρ = P0 * ρ * P0 + P1 * ρ * P1`

As a matrix, `dephase ρ` has the diagonal entries of $\\rho$ and zeros off the diagonal. It is
what happens to the qubit when something measures it in the basis $|0\\rangle$, $|1\\rangle$ and the
outcome is discarded.

Is it a channel? You are asked to supply two Kraus operators for it. The facts you need:

`P0_sq : P0 * P0 = P0` and `P1_sq : P1 * P1 = P1`

`P0_add_P1 : P0 + P1 = 1`

`P0_adjoint : P0ᴴ = P0` and `P1_adjoint : P1ᴴ = P1`

An operator that equals its adjoint, $A^\\dagger = A$, is called Hermitian.

The goal begins with `∃ K L`, \"there exist `K` and `L`\". The tactic `use A, B` supplies them:
it puts `A` for `K` and `B` for `L`, and leaves you to prove the rest of the statement.
"

namespace QI

/-- Dephasing has Kraus operators that satisfy the condition of a channel. -/
Statement dephase_kraus :
    ∃ K L : Op, Kᴴ * K + Lᴴ * L = 1 ∧ ∀ ρ : Op, K * ρ * Kᴴ + L * ρ * Lᴴ = dephase ρ := by
  Hint "Supply the two operators: `use P0, P1`."
  use P0, P1
  constructor
  Hint "First the condition on the Kraus operators. The projectors are Hermitian, square to themselves and add up to one. Use these facts in that order."
  Hint (hidden := true) "Type `rw [P0_adjoint, P1_adjoint, P0_sq, P1_sq, P0_add_P1]`."
  Branch
    rw [P0_adjoint]
    Hint "The next rule is `P1_adjoint`; four rules of this step are left."
    Hint (hidden := true) "Type `rw [P1_adjoint]`."
    rw [P1_adjoint]
    Hint "The next rule is `P0_sq`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [P0_sq]`."
    rw [P0_sq]
    Hint "The next rule is `P1_sq`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [P1_sq]`."
    rw [P1_sq]
    Hint "The next rule is `P0_add_P1`, the last of this step."
    Hint (hidden := true) "Type `rw [P0_add_P1]`."
    rw [P0_add_P1]
  rw [P0_adjoint, P1_adjoint, P0_sq, P1_sq, P0_add_P1]
  intro ρ
  Hint "Remove the adjoints and unfold the definition of `dephase`."
  Hint (hidden := true) "Type `rw [P0_adjoint, P1_adjoint, dephase_def]`."
  Branch
    rw [P0_adjoint]
    Hint "The next rule is `P1_adjoint`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [P1_adjoint]`."
    rw [P1_adjoint]
    Hint "The next rule is `dephase_def`, the last of this step."
    Hint (hidden := true) "Type `rw [dephase_def]`."
    rw [dephase_def]
  rw [P0_adjoint, P1_adjoint, dephase_def]

end QI

Conclusion "
Dephasing is a channel with Kraus operators $P_0$ and $P_1$. The choice is not unique. With
the number $c = 1/\\sqrt{2}$ of Pauli World, the operators $c\\,1$ and $cZ$ give the map
$\\rho \\mapsto \\frac{1}{2}(\\rho + Z\\rho Z)$, a phase flip that happens with probability one half. $Z\\rho Z$
has the diagonal entries of $\\rho$ and the off-diagonal entries with the opposite sign, so
this is the same map.
"

NewDefinition QI.P0 QI.P1 QI.dephase
NewTheorem QI.dephase_def QI.P0_adjoint QI.P1_adjoint QI.P0_sq QI.P1_sq QI.P0_add_P1 QI.kraus_trace

open QI
