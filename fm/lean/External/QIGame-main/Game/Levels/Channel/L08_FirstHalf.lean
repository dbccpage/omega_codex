import Game.Levels.Channel.L07_Hermitian

World "Channel"
Level 8
Title "The interaction, first half"

Introduction "
The environment qubit starts in $|0\\rangle$, that is, in the state $P_0$. Before the interaction
the pair is in the product state $\\rho \\otimes P_0$; afterwards it is in `CNOT * (ρ ⊗ P0) * CNOTᴴ`,
which by level 7 is `CNOT * (ρ ⊗ P0) * CNOT`.

You compute this in two steps. Here is the first: the product with the gate on the left.

A remark on what you will see. Lean prints `(P0 * ρ) ⊗ P0` as `P0 * ρ ⊗ P0` and
`(P1 * ρ) ⊗ (P1 * X)` as `P1 * ρ ⊗ P1 * X`, without the brackets, because `*` binds more
tightly than `⊗`.
"

namespace QI

/-- The controlled-NOT gate applied from the left to $\rho \otimes P_0$. -/
Statement CNOT_env (ρ : Op) : CNOT * (ρ ⊗ P0) = (P0 * ρ) ⊗ P0 + (P1 * ρ) ⊗ (P1 * X) := by
  Hint "Unfold the gate, distribute over its two terms with `add_mul`, and multiply factor by factor."
  rw [CNOT_def, add_mul, kron_mul, kron_mul]
  Hint (hidden := true) "Write `X * P0` as `P1 * X` with `X_mul_P0`, as in level 5."
  rw [X_mul_P0]
  tidy

end QI

Conclusion "This is half of the evolution and not yet a state. The next level multiplies from the right."

NewTheorem QI.CNOT_adjoint

open QI
