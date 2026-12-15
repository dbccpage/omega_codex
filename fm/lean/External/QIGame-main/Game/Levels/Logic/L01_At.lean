import Game.Levels.Pauli

World "Logic"
Level 1
Title "Rewriting an assumption"

Introduction "
A level can come with assumptions. They are listed above the goal, each with a name. Here
the assumption is called `h`.

Until now `rw` changed the goal. `rw [rule] at h` changes the assumption `h` instead.

When an assumption says exactly what the goal says, `exact h` closes the goal. If it says
the same with the two sides exchanged, `symm` first exchanges the sides of the goal.

In Pauli World you proved `H_X_H : H * X * H = Z`.
"

namespace QI

/-- An operator that commutes with $HXH$ commutes with $Z$. -/
Statement (A : Op) (h : A * (H * X * H) = H * X * H * A) : A * Z = Z * A := by
  Hint "The assumption `h` contains `H * X * H`. Simplify it there: `rw [H_X_H] at h`."
  rw [H_X_H] at h
  Hint "Now `h` is the goal, word for word: `exact h`."
  exact h

end QI

Conclusion "You changed what you know until it matched what you want. The opposite strategy, changing the goal, would have needed `← H_X_H`."

NewTactic exact symm
NewTheorem QI.H_X_H

open QI
