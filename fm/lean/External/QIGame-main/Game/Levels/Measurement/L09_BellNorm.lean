import Game.Levels.Measurement.L08_Error

World "Measurement"
Level 9
Title "The Bell state is normalised"

Introduction "
The Bell state is `Phi_def : Phi = c • (ket0 ⊗ᵥ ket0 + ket1 ⊗ᵥ ket1)`: an equal
superposition of $|00\\rangle$ and $|11\\rangle$. So level 3 applies once more, with product states for
$u$ and $v$. This time the four facts it asks for are not in your list; each is a short
computation with the rule for product states, $\\langle u \\otimes v | u' \\otimes v'\\rangle = \\langle u|u'\\rangle\\langle v|v'\\rangle$:

`inner_kprod : ⟪u ⊗ᵥ v, u' ⊗ᵥ v'⟫ = ⟪u, u'⟫ * ⟪v, v'⟫`.
"

namespace QI

/-- The Bell state is normalised. -/
Statement Phi_norm : ⟪Phi, Phi⟫ = 1 := by
  Hint (hidden := true) "Unfold `Phi`."
  rw [Phi_def]
  Hint "The goal is the conclusion of level 3, `super_norm`, with `|00⟩` for `u` and `|11⟩` for `v`. Apply it."
  Hint (hidden := true) "Type `apply super_norm`."
  apply super_norm
  Hint "It asks for four overlaps of product states. The first is `|00⟩` with itself. Factorise it with `inner_kprod` and put in the overlap of `ket0` with itself."
  Hint (hidden := true) "Type `rw [inner_kprod, inner_ket0_ket0]`."
  Branch
    rw [inner_kprod]
    Hint "The next rule is `inner_ket0_ket0`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_ket0_ket0]`."
    rw [inner_ket0_ket0]
  rw [inner_kprod, inner_ket0_ket0]
  tidy
  Hint (hidden := true) "The second overlap is `|11⟩` with itself: factorise it with `inner_kprod` and put in the overlap of `ket1` with itself."
  rw [inner_kprod, inner_ket1_ket1]
  tidy
  rw [inner_kprod, inner_ket0_ket1]
  tidy
  rw [inner_kprod, inner_ket1_ket0]
  tidy

end QI

Conclusion "The two product states $|00\\rangle$ and $|11\\rangle$ are orthogonal and normalised, and the Bell state is their equal superposition."

NewTheorem QI.inner_kprod QI.mul_zero QI.error_orth

open QI
