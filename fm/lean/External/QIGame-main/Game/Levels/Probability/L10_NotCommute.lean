import Game.Levels.Probability.L09_Impossible

World "Probability"
Level 10
Title "X and Z do not commute"

Introduction "
Pauli World began with `X_mul_Z : X * Z = -(Z * X)`. By itself this did not say that $X$
and $Z$ fail to commute: if $ZX$ were zero, both $XZ = -ZX$ and
$XZ = ZX$ would hold.

Now you can prove it. Compare one matrix element of the two products:

$\\langle 1|XZ|0\\rangle = 1$ and $\\langle 1|ZX|0\\rangle = -1$.

If the products were equal, $-1 = 1$ would follow, and then $1 = 0$ by

`eq_zero_of_neg_eq : -x = x → x = 0`.
"

namespace QI

/-- The Pauli operators $X$ and $Z$ do not commute. -/
Statement X_Z_not_comm : X * Z ≠ Z * X := by
  intro h
  Hint (strict := true) (hidden := true) "State the matrix element of `X * Z` between `ket1` and `ket0`, `⟪ket1, (X * Z) *ᵥ ket0⟫ = 1`, as a fact `h1`."
  have h1 : ⟪ket1, (X * Z) *ᵥ ket0⟫ = 1
  rw [← mulVec_mulVec, Z_ket0, X_ket0, inner_ket1_ket1]
  rw [h, ← mulVec_mulVec, X_ket0, Z_ket1, inner_neg_right, inner_ket1_ket1] at h1
  Hint (hidden := true) "`{h1}` says `-1 = 1`. Aim at `1 = 0`, the form in which `eq_zero_of_neg_eq` ends: apply `one_ne_zero`."
  apply one_ne_zero
  Hint (hidden := true) "The goal is `1 = 0`. A number that equals its own negative is zero."
  apply eq_zero_of_neg_eq
  exact h1

end QI

Conclusion "
The anticommutation of Pauli World now has its usual meaning: $X$ and $Z$ do not commute.
Two operators with a common eigenbasis commute, so $X$ and $Z$ have none.

In this world you proved that vectors are different, that a detected error changes a
state, and that the two weights of a measurement with two outcomes are probabilities.
"

NewTheorem QI.certain_outcome

open QI
