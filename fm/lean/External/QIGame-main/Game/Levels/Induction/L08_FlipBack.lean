import Game.Levels.Induction.L07_AllSquare

World "Induction"
Level 8
Title "Undoing a flip of every qubit"

Introduction "
`tpow X n` flips every qubit of the register. In this level you define its inverse: an
operator together with the proofs that it undoes the flip on both sides. You met this kind
of level in Logic World, where you supplied an inverse of $XZ$ with `use`. Here the two
equations are not among your assumptions, so Lean asks for them one after the other.

Here nothing has to be computed. The last level is in your list:

`tpow_sq : A * A = 1 → tpow A n * tpow A n = 1`

As in Two-Qubit World, `apply` replaces a goal by what the rule asks for, and `exact` hands
over a fact you own.
"

namespace QI

noncomputable section

/-- An inverse of the operator that flips every qubit of a register. -/
Statement flipInv (n : Nat) : Inverse (tpow X n) := by
  Hint "Which operator undoes a flip of every qubit? Supply it."
  Hint (hidden := true) "Type `use tpow X n`."
  use tpow X n
  Hint "Each of the two equations is `tpow X n * tpow X n = 1`, the conclusion of the last level. Apply it."
  Hint (hidden := true) "Type `apply tpow_sq`."
  apply tpow_sq
  exact X_sq
  apply tpow_sq
  exact X_sq

end

end QI

Conclusion "The proof did not look at the size of the register, and all it used about $X$ is that $X^2 = 1$: every operator that squares to one gives a register operator that is its own inverse."

NewTheorem QI.tpow_sq

open QI
