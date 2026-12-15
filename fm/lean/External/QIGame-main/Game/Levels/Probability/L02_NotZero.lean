import Game.Levels.Probability.L01_NotEqual

World "Probability"
Level 2
Title "A normalised vector is not zero"

Introduction "
A normalised vector has $\\langle \\psi|\\psi\\rangle = 1$. The zero vector has overlap zero with every vector,

`inner_zero_right : ⟪u, 0⟫ = 0`.

So a normalised vector cannot be the zero vector.
"

namespace QI

/-- A normalised vector is not the zero vector. -/
Statement ne_zero_of_norm {n : Nat} (ψ : Vec n) (h : ⟪ψ, ψ⟫ = 1) : ψ ≠ 0 := by
  intro h0
  Hint "Aim at `0 = 1` again."
  Hint (hidden := true) "Type `apply zero_ne_one`."
  apply zero_ne_one
  Hint "Write the `1` as `⟪ψ, ψ⟫` with `← h`, put the zero vector for `ψ` with `{h0}`, and use `inner_zero_right`."
  Hint (hidden := true) "Type `rw [← h, {h0}, inner_zero_right]`."
  Branch
    rw [← h]
    Hint "The next rule is `{h0}`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [{h0}]`."
    rw [h0]
    Hint "The next rule is `inner_zero_right`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_zero_right]`."
    rw [inner_zero_right]
  rw [← h, h0, inner_zero_right]

end QI

Conclusion "A pure state is represented by a normalised vector, so never by the zero vector."

NewTheorem QI.inner_zero_right QI.c_ne_zero

open QI
