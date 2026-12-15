import Game.Levels.Measurement.L01_Orthogonal

World "Measurement"
Level 2
Title "Unitaries preserve overlaps"

Introduction "
An operator in the right slot can be moved to the left slot, where it appears as its
adjoint:

`inner_mulVec : ⟪u, A *ᵥ v⟫ = ⟪Aᴴ *ᵥ u, v⟫`.

In bra-ket notation both sides are $\\langle u|A|v\\rangle$.
"

namespace QI

/-- A unitary applied to both states leaves their inner product unchanged. -/
Statement unitary_inner {n : Nat} (U : Mat n) (u v : Vec n) (h : Uᴴ * U = 1) : ⟪U *ᵥ u, U *ᵥ v⟫ = ⟪u, v⟫ := by
  Hint "Move the `U` in the right slot to the left slot with `inner_mulVec`, and combine the two operators that now stand there into one."
  Hint (hidden := true) "Type `rw [inner_mulVec, mulVec_mulVec]`."
  Branch
    rw [inner_mulVec]
    Hint "The next rule is `mulVec_mulVec`, the last of this step."
    Hint (hidden := true) "Type `rw [mulVec_mulVec]`."
    rw [mulVec_mulVec]
  rw [inner_mulVec, mulVec_mulVec]
  rw [h]
  tidy

end QI

Conclusion "With $u = v$: a unitary keeps a normalised state normalised. With two different normalised states it keeps their overlap, whose squared modulus is the probability of finding the one when the other was prepared."

NewTheorem QI.inner_mulVec QI.basis_orth

open QI
