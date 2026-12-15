import Game.Levels.Circuit.L09_Conjugate

World "Circuit"
Level 9
Title "Reading a bit through the Bell state"

Introduction "
Two parties share the Bell state. The first flips her qubit, or does not, and sends it
over. The second runs the inverse circuit on both qubits. You will show that without the
flip he finds $|00\\rangle$, and with it $|01\\rangle$. So he reads the bit exactly.

This is half of superdense coding; the other half uses $Z$ in the same way.

Write `Phi` as the prepared state, using `bell_prep` from right to left. Then all operators
act one after another on `ket0 ⊗ᵥ ket0`, and `mulVec_mulVec : A *ᵥ (B *ᵥ ψ) = (A * B) *ᵥ ψ`
combines them into one product.

Without the flip that product should take the shape of level 6,
`(H ⊗ 1) * CNOT * (CNOT * (H ⊗ 1))`, so the two inner operators are combined first.
`mulVec_mulVec CNOT` names the first factor `A` and so tells `rw` where to act, as
`mul_assoc (H ⊗ 1) CNOT` did in the last level. With the flip, combining from the outside
gives the product of the last level.
"

namespace QI

/-- The inverse circuit returns $|00\rangle$ from the Bell state, and $|01\rangle$ if the first qubit was flipped. -/
Statement dense : ((H ⊗ 1) * CNOT) *ᵥ Phi = ket0 ⊗ᵥ ket0 ∧
    ((H ⊗ 1) * CNOT) *ᵥ ((X ⊗ 1) *ᵥ Phi) = ket0 ⊗ᵥ ket1 := by
  Hint (hidden := true) "Replace `Phi` by the circuit that prepares it: `bell_prep`, read from right to left. This acts in both halves of the goal."
  rw [← bell_prep]
  constructor
  Hint (strict := true) (hidden := true) "Without the flip, the inverse circuit meets the circuit, and level 6 says that they cancel. Put its two equations among your assumptions as `h1` and `h2`, as in level 7."
  cases bell_undo with h1 h2
  Hint (hidden := true) "Combine the two gates of the preparation first: giving `mulVec_mulVec` the first factor `CNOT` selects that pair. Then combine the result with the inverse circuit on its left, and cancel with `h1`."
  rw [mulVec_mulVec CNOT, mulVec_mulVec, h1]
  tidy
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  Hint (hidden := true) "The five factors of the operator product are the left side of `decode_X`, the last level."
  rw [decode_X]
  rw [kron_mulVec, Z_ket0, X_ket0]

end QI

Conclusion "
One qubit was sent, and it carried a bit that the receiver reads with certainty, although
the sender touched only her own half of the shared state. If she also chooses,
independently, whether to apply $Z$, the four choices $1$, $X$, $Z$, $ZX$ are decoded as
$|00\\rangle$, $|01\\rangle$, $|10\\rangle$, $|11\\rangle$: two bits with one qubit and one shared Bell pair.

You have worked through the standard toolkit of two-qubit circuits: truth tables,
inverses, the way Pauli operators pass through a gate, and a first protocol.
"

NewTheorem QI.decode_X

open QI
