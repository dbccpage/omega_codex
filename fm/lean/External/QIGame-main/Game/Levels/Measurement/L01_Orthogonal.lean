import Game.Levels.TwoQubit

World "Measurement"
Level 1
Title "Orthogonal states"

Introduction "
`⟪u, v⟫` is the inner product of the vectors $u$ and $v$, a number. The first slot is the
bra: `⟪u, v⟫` is $\\langle u | v\\rangle$. For the basis states of a qubit,

`inner_ket0_ket0 : ⟪ket0, ket0⟫ = 1` and `inner_ket1_ket1 : ⟪ket1, ket1⟫ = 1`,

`inner_ket0_ket1 : ⟪ket0, ket1⟫ = 0` and `inner_ket1_ket0 : ⟪ket1, ket0⟫ = 0`.

The brackets are in the Symbols tab of the inventory; you can also type `⟪` as `\\<<` and
`⟫` as `\\>>`.
"

namespace QI

/-- A bit flip sends $|0\rangle$ to a state orthogonal to it. -/
Statement basis_orth : ⟪ket0, X *ᵥ ket0⟫ = 0 := by
  Hint "Let `X` act on `ket0` first. What remains is one of the four values above."
  Hint (hidden := true) "Type `rw [X_ket0, inner_ket0_ket1]`."
  Branch
    rw [X_ket0]
    Hint "The next rule is `inner_ket0_ket1`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_ket0_ket1]`."
    rw [inner_ket0_ket1]
  rw [X_ket0, inner_ket0_ket1]

end QI

Conclusion "In bra-ket notation this is $\\langle 0|X|0\\rangle = \\langle 0|1\\rangle = 0$."

NewDefinition QI.inner
NewTheorem QI.inner_ket0_ket0 QI.inner_ket1_ket1 QI.inner_ket0_ket1 QI.inner_ket1_ket0

open QI
