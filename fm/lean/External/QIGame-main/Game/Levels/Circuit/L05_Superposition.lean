import Game.Levels.Circuit.L04_FlipSpreads

World "Circuit"
Level 4
Title "A superposition"

Introduction "
The Hadamard operator turns a basis state into an equal superposition. Recall
`H_def : H = c • (X + Z)` with $c = 1/\\sqrt{2}$. A number in front of an operator can be taken
out of its action:

`smul_mulVec : (z • A) *ᵥ ψ = z • (A *ᵥ ψ)`.
"

namespace QI

/-- The Hadamard operator sends $|0\rangle$ to the equal superposition of $|0\rangle$ and $|1\rangle$. -/
Statement H_ket0 : H *ᵥ ket0 = c • (ket0 + ket1) := by
  Hint "Unfold `H`, take the number out, and let the sum act term by term."
  Hint (hidden := true) "Type `rw [H_def, smul_mulVec, add_mulVec]`."
  Branch
    rw [H_def]
    Hint "The next rule is `smul_mulVec`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [smul_mulVec]`."
    rw [smul_mulVec]
    Hint "The next rule is `add_mulVec`, the last of this step."
    Hint (hidden := true) "Type `rw [add_mulVec]`."
    rw [add_mulVec]
  rw [H_def, smul_mulVec, add_mulVec]
  Hint (hidden := true) "Let `X` and `Z` act on `ket0`. The two terms come out in the other order, which `add_comm` exchanges. Type `rw [X_ket0, Z_ket0, add_comm]`."
  Branch
    rw [X_ket0]
    Hint (hidden := true) "Go on with `Z_ket0`. Type `rw [Z_ket0]`."
    rw [Z_ket0]
    Hint (hidden := true) "Go on with `add_comm`. Type `rw [add_comm]`."
    rw [add_comm]
  rw [X_ket0, Z_ket0, add_comm]

end QI

NewTheorem QI.smul_mulVec QI.CNOT_X

open QI
