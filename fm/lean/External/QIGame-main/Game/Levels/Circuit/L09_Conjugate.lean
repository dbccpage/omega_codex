import Game.Levels.Circuit.L08_Backwards

World "Circuit"
Level 8
Title "A gate seen through the circuit"

Introduction "
Suppose a bit flip acts on the first qubit between the circuit and its inverse. Seen from
outside, the three together are a single operator on the two qubits. Which one?

Use `CNOT_X` to move the flip through the gate, then `CNOT_sq`, and at the end
`H_X_H : H * X * H = Z`. Brackets have to be moved along the way; name the factors, as in
`mul_assoc (H ⊗ 1) CNOT`.
"

namespace QI

/-- A bit flip on the first qubit, between the Bell circuit and its inverse, acts as $Z \otimes X$. -/
Statement decode_X : (H ⊗ 1) * CNOT * (X ⊗ 1) * CNOT * (H ⊗ 1) = Z ⊗ X := by
  Hint "Group `CNOT * (X ⊗ 1)` by giving `mul_assoc` its first two factors, `H ⊗ 1` and `CNOT`, and move the flip through the gate with `CNOT_X`."
  Hint (hidden := true) "Type `rw [mul_assoc (H ⊗ 1) CNOT, CNOT_X]`."
  Branch
    rw [mul_assoc (H ⊗ 1) CNOT]
    Hint "The next rule is `CNOT_X`, the last of this step."
    Hint (hidden := true) "Type `rw [CNOT_X]`."
    rw [CNOT_X]
  rw [mul_assoc (H ⊗ 1) CNOT, CNOT_X]
  Hint "Bring the two controlled-NOTs together: move brackets to the right twice, naming the first factor each time, `H ⊗ 1` and then `X ⊗ X`. Then cancel with `CNOT_sq`."
  rw [mul_assoc (H ⊗ 1), mul_assoc (X ⊗ X), CNOT_sq]
  tidy
  rw [kron_mul, kron_mul, H_X_H]
  tidy

end QI

Conclusion "The flip on one qubit has become $Z$ on the first and $X$ on the second. Acting on $|00\\rangle$, that changes only the second qubit."

NewDefinition QI.bellInv

open QI
