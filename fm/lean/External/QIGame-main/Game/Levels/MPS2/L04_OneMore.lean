import Game.Levels.MPS2.L03_DifferentEnds

World "MPS2"
Level 4
Title "One qubit more"

Introduction "
The vector on $n + 2$ qubits is built from vectors on $n + 1$ qubits. The trace is cyclic,
so the matrix of the last qubit can be moved to the front,

$\\operatorname{tr}(B A_{s_0} \\cdots A_{s_n} A_s) = \\operatorname{tr}(A_s B A_{s_0} \\cdots A_{s_n})$,

so the first $n + 1$ qubits see the boundary matrix $A_s B$:

`mpsVec_succ : mpsVec A (n + 1) B = ∑ s, mpsVec A n (A s * B) ⊗ᵥ bket s`

Here `u ⊗ᵥ v` is the tensor product of two vectors, as in Two-Qubit World. Write the rule
out for the GHZ tensor.
"

namespace QI

/-- For the GHZ tensor, the vector on one qubit more is the sum of two branches, one for each value of the last qubit. -/
Statement ghz_step (n : Nat) (B : Mat 2) :
    mpsVec ghz (n + 1) B = mpsVec ghz n (P0 * B) ⊗ᵥ ket0 + mpsVec ghz n (P1 * B) ⊗ᵥ ket1 := by
  Hint "Unfold the vector on one qubit more with `mpsVec_succ`."
  Hint (hidden := true) "Type `rw [mpsVec_succ]`."
  rw [mpsVec_succ]
  Hint "Open the sum over the last qubit with `sum_two`, then replace the tensor by the projectors and `bket` by the basis vectors, as in level 1."
  rw [sum_two, ghz_zero, ghz_one, bket_zero, bket_one]

end QI

Conclusion "In the first branch the last qubit is $|0\\rangle$ and the others carry the boundary matrix $P_0 B$. In the second it is $|1\\rangle$ and the boundary matrix is $P_1 B$."

NewTheorem QI.mpsVec_succ QI.trace_diff

open QI
