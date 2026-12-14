import Game.Levels.MPS2.L06_Ring

World "MPS2"
Level 7
Title "The GHZ state and its symmetry"

Introduction "
The closing level of this world. Induction World defined the GHZ state of $n + 1$ qubits with
its normalisation,

`ghzState_def : ghzState n = c • (kpow ket0 n + kpow ket1 n)`, with $c = 1/\\sqrt{2}$,

and proved how an operator on every qubit acts on a product state,

`tpow_mulVec : tpow A n *ᵥ kpow v n = kpow (A *ᵥ v) n`,

where `tpow X n` is $X$ on every qubit. Level 6 is in your list as `ghz_vec`. With it both
facts carry over to the matrix product state. The GHZ state is the matrix product state of
the tensor `ghz` on a ring, times $c$; and a flip of every qubit leaves that matrix
product state unchanged.
"

namespace QI

/-- The GHZ state is $c$ times the matrix product state of the GHZ tensor on a ring, and a flip of every qubit leaves that matrix product state unchanged. -/
Statement ghz_mps (n : Nat) :
    ghzState n = c • mpsVec ghz n 1 ∧ tpow X n *ᵥ mpsVec ghz n 1 = mpsVec ghz n 1 := by
  constructor
  Hint (hidden := true) "The GHZ state. Unfold it on the left, and use level 6 on the right."
  rw [ghzState_def, ghz_vec]
  rw [ghz_vec]
  rw [mulVec_add, tpow_mulVec, tpow_mulVec]
  rw [X_ket0, X_ket1]
  rw [add_comm]

end QI

Conclusion "Up to the factor $c$, two matrices of size $2 \\times 2$ describe the GHZ state for every number of qubits. You proved the symmetry on the vector of the register, where the flip exchanges $|00\\cdots0\\rangle$ and $|11\\cdots1\\rangle$. A remark that this world does not prove: in the tensor the flip exchanges the two projectors, and since $XP_0X = P_1$ and $XP_1X = P_0$ this is a conjugation of both matrices with $X$, a change of gauge as in level 3."

NewTheorem QI.ghz_vec

open QI
