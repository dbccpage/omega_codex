import Game.Levels.Circuit.L01_Table

World "Circuit"
Level 2
Title "Twice is nothing"

Introduction "
The two halves of level 1 are in your list as `CNOT_ket0` and `CNOT_ket1`.

Applying the gate twice flips the target twice or not at all. To prove `CNOT * CNOT = 1`
you expand the product of two sums into four terms. The projectors satisfy $P_0^2 = P_0$, $P_1^2 = P_1$ and $P_0 P_1 = P_1 P_0 = 0$,

`P0_sq : P0 * P0 = P0`, `P1_sq : P1 * P1 = P1`, `P0_mul_P1 : P0 * P1 = 0`, `P1_mul_P0 : P1 * P0 = 0`

so the two mixed terms vanish (`zero_kron : 0 ⊗ B = 0`, which `tidy` knows). What survives is
$P_0 \\otimes 1 + P_1 \\otimes 1$, and the projectors add up to the identity, $P_0 + P_1 = 1$:

`add_kron : (A + B) ⊗ C = A ⊗ C + B ⊗ C` and `P0_add_P1 : P0 + P1 = 1`.
"

namespace QI

/-- The controlled-NOT is its own inverse. -/
Statement CNOT_sq : CNOT * CNOT = 1 := by
  rw [CNOT_def, mul_add, add_mul, add_mul]
  rw [kron_mul, kron_mul, kron_mul, kron_mul]
  Hint "Multiply the projectors. In the two outer terms a projector is squared; the two middle terms contain orthogonal projectors."
  Hint (hidden := true) "Type `rw [P0_sq, P1_sq, P1_mul_P0, P0_mul_P1]`."
  Branch
    rw [P0_sq]
    Hint "The next rule is `P1_sq`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [P1_sq]`."
    rw [P1_sq]
    Hint "The next rule is `P1_mul_P0`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [P1_mul_P0]`."
    rw [P1_mul_P0]
    Hint "The next rule is `P0_mul_P1`, the last of this step."
    Hint (hidden := true) "Type `rw [P0_mul_P1]`."
    rw [P0_mul_P1]
  rw [P0_sq, P1_sq, P1_mul_P0, P0_mul_P1]
  rw [X_sq]
  tidy
  Hint "The goal is `P0 ⊗ 1 + P1 ⊗ 1 = 1`. Collect the two terms into `(P0 + P1) ⊗ 1` with `← add_kron`, and add the projectors."
  Hint (hidden := true) "Type `rw [← add_kron, P0_add_P1]`."
  Branch
    rw [← add_kron]
    Hint "The next rule is `P0_add_P1`, the last of this step."
    Hint (hidden := true) "Type `rw [P0_add_P1]`."
    rw [P0_add_P1]
  rw [← add_kron, P0_add_P1]
  exact one_kron_one

end QI

Conclusion "A gate that is its own inverse can be undone by applying it again. You will use this to run a circuit backwards."

NewTheorem QI.P0_sq QI.P1_sq QI.P0_mul_P1 QI.P1_mul_P0 QI.P0_add_P1 QI.zero_kron QI.kron_zero QI.add_kron QI.kron_add QI.CNOT_ket0 QI.CNOT_ket1

open QI
