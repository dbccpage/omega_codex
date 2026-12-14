import Game.Levels.Channel.L06_PartialTrace

World "Channel"
Level 7
Title "A Hermitian gate"

Introduction "
Let the qubit interact with a second qubit, which plays the environment. The interaction
is the controlled-NOT gate $P_0 \\otimes 1 + P_1 \\otimes X$,

`CNOT_def : CNOT = P0 ⊗ 1 + P1 ⊗ X`,

with the system as control: the environment qubit is flipped when the system is in $|1\\rangle$.

Under a unitary $U$ the state $M$ of the pair becomes $UMU^\\dagger$. For the computation it
helps to know that this gate is its own adjoint. The rules:

`adjoint_add : (A + B)ᴴ = Aᴴ + Bᴴ`

`adjoint_kron : (A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`

`adjoint_one : 1ᴴ = 1` and `X_adjoint : Xᴴ = X`
"

namespace QI

/-- The controlled-NOT gate is Hermitian. -/
Statement CNOT_adjoint : CNOTᴴ = CNOT := by
  Hint "Unfold the gate on both sides, then take the adjoint term by term with `adjoint_add` and factor by factor with `adjoint_kron`."
  Hint (hidden := true) "Type `rw [CNOT_def, adjoint_add, adjoint_kron, adjoint_kron]`."
  Branch
    rw [CNOT_def]
    Hint "The next rule is `adjoint_add`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [adjoint_add]`."
    rw [adjoint_add]
    Hint "The next rule is `adjoint_kron`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [adjoint_kron]`."
    rw [adjoint_kron]
    Hint "The next rule is `adjoint_kron`, the last of this step."
    Hint (hidden := true) "Type `rw [adjoint_kron]`."
    rw [adjoint_kron]
  rw [CNOT_def, adjoint_add, adjoint_kron, adjoint_kron]
  Hint "Every factor is Hermitian: the two projectors, the identity and `X`."
  Hint (hidden := true) "Type `rw [P0_adjoint, P1_adjoint, adjoint_one, X_adjoint]`."
  Branch
    rw [P0_adjoint]
    Hint "The next rule is `P1_adjoint`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [P1_adjoint]`."
    rw [P1_adjoint]
    Hint "The next rule is `adjoint_one`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [adjoint_one]`."
    rw [adjoint_one]
    Hint "The next rule is `X_adjoint`, the last of this step."
    Hint (hidden := true) "Type `rw [X_adjoint]`."
    rw [X_adjoint]
  rw [P0_adjoint, P1_adjoint, adjoint_one, X_adjoint]

end QI

Conclusion "Applying the gate twice does nothing: if the system is in $|0\\rangle$ the environment is left alone both times, and if it is in $|1\\rangle$ the environment is flipped twice, and $X^2 = 1$. So $\\operatorname{CNOT}^2 = 1$; Quantum Circuit World proves this in Lean. With this level, $\\operatorname{CNOT}^\\dagger \\operatorname{CNOT} = 1$: the gate is unitary."

NewDefinition QI.CNOT
NewTheorem QI.CNOT_def QI.adjoint_add QI.adjoint_one QI.X_adjoint QI.ptrace_prod

open QI
