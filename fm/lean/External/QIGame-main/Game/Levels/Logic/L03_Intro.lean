import Game.Levels.Logic.L02_BothSides

World "Logic"
Level 3
Title "If … then"

Introduction "
\"If $P$ then $Q$\" is written `P → Q`. To prove it you assume $P$ and prove $Q$. The tactic
`intro h` does the assuming: it moves `P` above the goal and names it `h`.
"

namespace QI

/-- An operator that commutes with $B$ commutes with $B^2$. -/
Statement comm_sq (A B : Op) : A * B = B * A → A * (B * B) = B * B * A := by
  Hint "Assume the premise: `intro h`."
  intro h
  Hint "Move `A` past the first `B`: regroup so that `A * B` appears, then use `h`."
  rw [← mul_assoc, h]
  Hint "And past the second: regroup the other way, then use `h` again."
  rw [mul_assoc, h]
  Hint "Only the brackets differ now."
  rw [mul_assoc]

end QI

Conclusion "`comm_sq` is now one of your theorems. The next level shows how to use a theorem that has a premise, taking `X_cancel` as the example."

NewTactic intro
NewTheorem QI.X_cancel

open QI
