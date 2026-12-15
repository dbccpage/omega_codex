import Game.Levels.Pauli.L03_Assoc

World "Pauli"
Level 4
Title "Rewriting backwards"

Introduction "
Here the brackets are too far to the right: in `X * (X * Z)` the product `X * X`
does not occur.

An equation can be used in either direction. `rw [← mul_assoc]` turns `A * (B * C)`
into `A * B * C`. Type the arrow as `\\l`.

`rw` changes every copy of what it finds. When you want only one of them, count the
copies from the left through the whole goal and name the one you mean:
`nth_rewrite 2 [← mul_one A]` turns `A * 1 = A` into `A * 1 = A * 1` and leaves the
first `A` alone, whereas `rw [← mul_one A]` would change both. You do not need it here.

Writing `repeat` in front of a step does it again and again until it no longer applies:
`repeat rw [← mul_assoc]` moves every bracket of a product to the left.
"

namespace QI

/-- Two bit flips cancel, with the brackets on the right. -/
Statement : X * (X * Z) = Z := by
  Hint "Move the brackets to the left with `rw [← mul_assoc]`."
  rw [← mul_assoc]
  Hint "This is the goal of level 2."
  Hint (hidden := true) "Type `rw [X_sq, one_mul]`."
  Branch
    rw [X_sq]
    Hint "The next rule is `one_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [one_mul]`."
    rw [one_mul]
  rw [X_sq, one_mul]

end QI

Conclusion "
Moving brackets back and forth to expose a product you know is the basic move of this world.
"

NewTactic nth_rewrite
NewHiddenTactic «repeat»

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
