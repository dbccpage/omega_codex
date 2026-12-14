import Game.Levels.Logic.L05_Forall

World "Logic"
Level 6
Title "Operators act on states"

Introduction "
A state of a qubit is written `ψ : Ket`, a vector with two components, and `A *ᵥ ψ` is
the operator $A$ applied to $\\psi$. Type `*ᵥ` as `*\\_v`. Lean writes `A *ᵥ B *ᵥ ψ` for
`A *ᵥ (B *ᵥ ψ)`: the operator nearest to the state acts first. Applying two operators in
turn is applying their product, $A(B\\psi) = (AB)\\psi$:

`mulVec_mulVec : A *ᵥ (B *ᵥ ψ) = (A * B) *ᵥ ψ`

`one_mulVec : 1 *ᵥ ψ = ψ`

A goal that begins with `∀` is proved like an implication: `intro ψ` fixes an arbitrary
state and names it `ψ`. Type `ψ` as `\\psi`, or click it in the Symbols tab of the
inventory.
"

namespace QI

/-- Flipping a qubit twice returns every state to itself. -/
Statement : ∀ ψ : Ket, X *ᵥ (X *ᵥ ψ) = ψ := by
  Hint "Fix an arbitrary state: `intro ψ`."
  intro ψ
  Hint (hidden := true) "Combine the two operators into one with `mulVec_mulVec`. Type `rw [mulVec_mulVec]`."
  rw [mulVec_mulVec]
  Hint (hidden := true) "Finish with `X_sq` and `one_mulVec`."
  rw [X_sq, one_mulVec]

end QI

Conclusion "The equation $X^2 = 1$ between operators has become a statement about every state."

NewDefinition QI.mulVec
NewTheorem QI.mulVec_mulVec QI.one_mulVec

open QI
