import Game.Levels.ManyQubit.L01_Site

World "ManyQubit"
Level 2
Title "Different qubits commute"

Introduction "
Operators on different qubits commute:

`site_comm h : site n i A * site n j B = site n j B * site n i A`

This rule has a condition, $i \\neq j$, written `i ≠ j`. In the statement below the condition is an assumption
with the name `h`, shown above the goal. You hand it to the rule: `site_comm h` is the rule
for these two sites, and `rw` finds the operators `A` and `B` in the goal by itself.
"

namespace QI

/-- A bit flip and a phase flip on different qubits commute. -/
Statement far_comm {n i j : Nat} (h : i ≠ j) : site n i X * site n j Z = site n j Z * site n i X := by
  Hint "Use `site_comm`, giving it the assumption `h`."
  Hint (hidden := true) "Type `rw [site_comm h]`."
  rw [site_comm h]

end QI

Conclusion "A rule with a condition is used like any other rule, once it has been given the proof of its condition."

NewTheorem QI.site_comm QI.site_sq

open QI
