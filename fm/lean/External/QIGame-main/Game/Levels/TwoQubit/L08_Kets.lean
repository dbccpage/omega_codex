import Game.Levels.TwoQubit.L07_Unitary

World "TwoQubit"
Level 7
Title "States"

Introduction "
In Logic World a state was an arbitrary vector $\\psi$, and an operator $A$ acted on it as
`A *ᵥ ψ`. Now come two particular states, the basis states $|0\\rangle$ and $|1\\rangle$ of a qubit, written `ket0` and `ket1`. You are given the action of $X$ and $Z$:

`X_ket0 : X *ᵥ ket0 = ket1`,  `X_ket1 : X *ᵥ ket1 = ket0`

`Z_ket0 : Z *ᵥ ket0 = ket0`,  `Z_ket1 : Z *ᵥ ket1 = -ket1`

The tensor product $u \\otimes v$ of two states is written `u ⊗ᵥ v`. A tensor product of operators acts
on it factor by factor, $(A \\otimes B)(u \\otimes v) = Au \\otimes Bv$:

`kron_mulVec : (A ⊗ B) *ᵥ (u ⊗ᵥ v) = (A *ᵥ u) ⊗ᵥ (B *ᵥ v)`

Signs leave a tensor product of states by `neg_kprod` and `kprod_neg`.
"

namespace QI

/-- $X \otimes Z$ maps the state $|01\rangle$ to $-|11\rangle$. -/
Statement : (X ⊗ Z) *ᵥ (ket0 ⊗ᵥ ket1) = -(ket1 ⊗ᵥ ket1) := by
  Hint "Let each operator act on its own factor with `kron_mulVec`."
  Hint (hidden := true) "Type `rw [kron_mulVec]`."
  rw [kron_mulVec]
  Hint "Now use the action of `X` on `ket0` and of `Z` on `ket1`."
  Hint (hidden := true) "Type `rw [X_ket0, Z_ket1]`."
  Branch
    rw [X_ket0]
    Hint "The next rule is `Z_ket1`, the last of this step."
    Hint (hidden := true) "Type `rw [Z_ket1]`."
    rw [Z_ket1]
  rw [X_ket0, Z_ket1]
  Hint "The sign sits in the right factor. Pull it out with `kprod_neg`."
  Hint (hidden := true) "Type `rw [kprod_neg]`."
  rw [kprod_neg]

end QI

Conclusion "
A product state stays a product state under a product of operators.
"

NewDefinition QI.ket0 QI.ket1 QI.kprod
NewTheorem QI.X_ket0 QI.X_ket1 QI.Z_ket0 QI.Z_ket1 QI.kron_mulVec QI.neg_kprod QI.kprod_neg QI.kron_unitary

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
