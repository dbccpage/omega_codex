import Game.Levels.TwoQubit.L08_Kets

World "TwoQubit"
Level 8
Title "The Bell state, first check"

Introduction "
The Bell state is the sum of two product states, $|\\Phi\\rangle = c\\,(|00\\rangle + |11\\rangle)$:

`Phi_def : Phi = c • (ket0 ⊗ᵥ ket0 + ket1 ⊗ᵥ ket1)`

with $c = 1/\\sqrt{2}$ as before. It is not itself a product state, but it is a sum of two,
and the action of an operator is linear:

`mulVec_smul : A *ᵥ (z • u) = z • (A *ᵥ u)`

`mulVec_add : A *ᵥ (u + v) = A *ᵥ u + A *ᵥ v`
"

namespace QI

/-- The Bell state is unchanged by $X \otimes X$. -/
Statement XX_Phi : (X ⊗ X) *ᵥ Phi = Phi := by
  Hint "Unfold the Bell state on both sides with `Phi_def`, then let the operator pass the number with `mulVec_smul` and the sum with `mulVec_add`."
  Hint (hidden := true) "Type `rw [Phi_def, mulVec_smul, mulVec_add]`."
  Branch
    rw [Phi_def]
    Hint "The next rule is `mulVec_smul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [mulVec_smul]`."
    rw [mulVec_smul]
    Hint "The next rule is `mulVec_add`, the last of this step."
    Hint (hidden := true) "Type `rw [mulVec_add]`."
    rw [mulVec_add]
  rw [Phi_def, mulVec_smul, mulVec_add]
  Hint (hidden := true) "Each term is a product state. Use `kron_mulVec` twice, then the action of `X` on `ket0` and on `ket1`."
  rw [kron_mulVec, kron_mulVec, X_ket0, X_ket1]
  Hint (hidden := true) "The two terms of the sum on the left are in the opposite order from the right side. Exchange them with `add_comm`."
  rw [add_comm]

end QI

Conclusion "
Flipping both qubits exchanges $|00\\rangle$ and $|11\\rangle$, and the Bell state contains both equally.
"

NewDefinition QI.Phi
NewTheorem QI.Phi_def QI.mulVec_smul QI.mulVec_add

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
