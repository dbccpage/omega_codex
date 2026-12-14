import Game.Levels.TwoQubit.L02_SquareAny

World "TwoQubit"
Level 3
Title "Using what you proved"

Introduction "
The last level is now a rule in your list:

`kron_sq : A * A = 1 → B * B = 1 → (A ⊗ B) * (A ⊗ B) = 1`

Read the chain of arrows as: if both facts before the arrows hold, the equation at the end
follows. The two facts are the assumptions `hA` and `hB` of level 2. The goal of this
level is that equation for $A = X$ and $B = Z$.

`apply kron_sq` compares the end of the rule with your goal, finds that `A` must be `X` and
`B` must be `Z`, and replaces the goal by two goals, to be proved in turn: `X * X = 1` and
`Z * Z = 1`. Each is a fact in your list, and `exact` hands it over, as in Logic World.
"

namespace QI

/-- The operator $X \otimes Z$ squares to the identity. -/
Statement : (X ⊗ Z) * (X ⊗ Z) = 1 := by
  Hint "The goal is the conclusion of `kron_sq`. Type `apply kron_sq`."
  apply kron_sq
  Hint "The rule asks for its first assumption, now with `X` for `A`. It is in your list from Pauli World as `X_sq`."
  exact X_sq
  Hint "And for the second, with `Z` for `B`."
  exact Z_sq

end QI

Conclusion "
Three lines, and no computation: the computation was done in level 2. A result with
assumptions is used by applying it and then supplying the assumptions. You will do this
often from now on.

Tensor products of Pauli operators are called Pauli strings. They return in Stabilizer Code World.
"

NewTheorem QI.kron_sq

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
