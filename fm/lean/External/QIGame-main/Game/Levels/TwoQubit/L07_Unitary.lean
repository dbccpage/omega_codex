import Game.Levels.TwoQubit.L05_TwoSigns

World "TwoQubit"
Level 6
Title "Unitaries on two sites"

Introduction "
The example at the end of level 5, that $X \\otimes X$ and $Z \\otimes Z$ commute, is in your list as
`XX_comm_ZZ`.

The adjoint $U^\\dagger$ of an operator $U$ is written `Uᴴ`. An operator is unitary when its adjoint
undoes it from both sides: $U^\\dagger U = 1$ and $U U^\\dagger = 1$. For square matrices each of the two
implies the other, but the rules of this game do not prove that, so both are stated.

The unitarity of $U$ and of $V$ is given as the assumptions `hU` and `hV`. Each is an
\"and\" of two equations, and so is the goal. As in Logic World, `cases hU with h1 h2`
takes an assumption apart and `constructor` splits the goal.

The adjoint of a tensor product is taken site by site, $(A \\otimes B)^\\dagger = A^\\dagger \\otimes B^\\dagger$:

`adjoint_kron : (A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`
"

namespace QI

/-- The tensor product of two unitaries is unitary. -/
Statement kron_unitary (U V : Op) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (U ⊗ V)ᴴ * (U ⊗ V) = 1 ∧ (U ⊗ V) * (U ⊗ V)ᴴ = 1 := by
  cases hU with h1 h2
  cases hV with h3 h4
  constructor
  Hint "First equation. Distribute the adjoint over the sites, then multiply site by site."
  Hint (hidden := true) "Type `rw [adjoint_kron, kron_mul]`."
  Branch
    rw [adjoint_kron]
    Hint "The next rule is `kron_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [adjoint_kron, kron_mul]
  Hint (hidden := true) "The sites carry `Uᴴ * U` and `Vᴴ * V`. Two of your four equations say what they are; then both sites carry the identity, which `one_kron_one` turns into `1`."
  rw [h1, h3, one_kron_one]
  rw [adjoint_kron, kron_mul]
  rw [h2, h4, one_kron_one]

end QI

Conclusion "
Gates applied in parallel to different qubits form a unitary.
"

NewTheorem QI.adjoint_kron QI.kron_anti_anti QI.XX_comm_ZZ
NewDefinition QI.adjoint

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
