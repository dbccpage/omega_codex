import Game.Metadata

World "Pauli"
Level 1
Title "Nothing to do"

Introduction "
A qubit is acted on by operators. This world uses four of them: the Pauli operators
$X$, $Y$, $Z$ and the Hadamard operator $H$. The product $XZ$ means: first $Z$, then $X$.
In Lean a product is written with `*`, so $XZ$ is typed `X * Z`.

In each level you are shown a **goal**, an equation to prove, and you prove it by typing
**tactics**, one instruction at a time.

The simplest tactic is `rfl`. It proves a goal whose two sides are literally the same.
"

namespace QI

/-- The product $XZ$ equals itself. -/
Statement : X * Z = X * Z := by
  Hint "Both sides are identical. Type `rfl` and press Enter."
  rfl

end QI

Conclusion "
That was the last free level. From now on the two sides will differ, and you will
have to transform one into the other.
"

NewTactic rfl
NewDefinition QI.X QI.Z

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
