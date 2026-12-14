import Game.Levels.Induction.L09_ProductStates

World "Induction"
Level 10
Title "The GHZ state of many qubits"

Introduction "
The closing level of this world. The GHZ state of $n + 1$ qubits is

`ghzState_def : ghzState n = c • (kpow ket0 n + kpow ket1 n)`,

that is $(|00\\cdots0\\rangle + |11\\cdots1\\rangle)/\\sqrt{2}$, with $c = 1/\\sqrt{2}$. For $n = 0$ it is the one-qubit state
$(|0\\rangle + |1\\rangle)/\\sqrt{2}$, for $n = 1$ the Bell state, for $n = 2$ the GHZ state of three qubits.

Flipping every qubit leaves it unchanged. You proved this for the Bell state in Two-Qubit
World by letting the operator act on each term. The same three steps work for any number
of qubits; the induction is inside the previous level.
"

namespace QI

/-- The GHZ state of any number of qubits is unchanged when every qubit is flipped. -/
Statement X_all_GHZ (n : Nat) : tpow X n *ᵥ ghzState n = ghzState n := by
  Hint (hidden := true) "Unfold the state on both sides with `ghzState_def`, and let the operator pass the number and the sum, as you did for the Bell state in Two-Qubit World."
  rw [ghzState_def, mulVec_smul, mulVec_add]
  Hint (hidden := true) "Each term is a product state. Use the previous level twice, then the action of `X` on `ket0` and `ket1`."
  rw [tpow_mulVec, tpow_mulVec, X_ket0, X_ket1]
  rw [add_comm]

end QI

Conclusion "
A statement about a state of any number of qubits, in three lines. The work was done once,
by induction, in the previous level. Stabilizer codes and circuits on many qubits are
handled in the same way: prove the rule for a register of any size once, then compute.
"

NewDefinition QI.ghzState
NewTheorem QI.ghzState_def QI.tpow_mulVec

open QI
