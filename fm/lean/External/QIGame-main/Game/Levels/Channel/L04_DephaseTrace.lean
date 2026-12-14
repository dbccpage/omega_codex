import Game.Levels.Channel.L03_Dephasing

World "Channel"
Level 4
Title "Dephasing keeps the trace"

Introduction "
No computation is needed here. Level 3 gives Kraus operators for dephasing, and level 2
says that a map with such operators keeps the trace.

`dephase_kraus` is a statement of the form \"there exist `K` and `L` such that …\". To use
it, take it apart: `cases dephase_kraus with K h` gives you an operator `K` and, as `h`,
what is known about it. The same tactic splits an assumption that is an \"and\", as in
Logic World.
"

namespace QI

/-- Dephasing preserves the trace. -/
Statement dephase_trace (ρ : Op) : trace (dephase ρ) = trace ρ := by
  Hint (strict := true) "Take the result of level 3 apart: `cases dephase_kraus with K h`."
  Hint (strict := true) (hidden := true) "Type `cases dephase_kraus with K h`."
  cases dephase_kraus with K h
  cases h with L h
  cases h with h1 h2
  Hint (hidden := true) "`{h2}` says that the map with the operators `{K}`, `{L}` is `dephase`. Use it backwards to replace `dephase ρ` in the goal; `rw` finds by itself for which `ρ` to use it."
  rw [← h2]
  Hint "The goal is the conclusion of level 2, `kraus_trace`. As in Logic World, applying the theorem replaces the goal by what the theorem needs."
  Hint (hidden := true) "Type `apply kraus_trace`."
  apply kraus_trace
  exact h1

end QI

Conclusion "You joined two earlier results without opening either of them. Nothing in this proof knows that the Kraus operators are $P_0$ and $P_1$."

NewTheorem QI.dephase_kraus

open QI
