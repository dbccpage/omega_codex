import Game.Levels.Measurement

World "Probability"
Level 1
Title "Not equal"

Introduction "
Until now nothing in the game said that any two numbers are different. One fact is now
handed to you, $1 \\neq 0$ and $0 \\neq 1$:

`one_ne_zero : 1 ≠ 0` and `zero_ne_one : 0 ≠ 1`.

For Lean, `A ≠ B` means: from `A = B` follows `False`, the statement that is never true. So
`A ≠ B` is an implication, and you treat it as one.

* To prove a goal `A ≠ B`, type `intro h`. You get the assumption `h : A = B` and the goal
  `False`: you have to derive a contradiction from your assumptions.
* To use a fact `A ≠ B` when the goal is `False`, type `apply` with its name. The goal
  becomes `A = B`.

Here: if $c$ were zero, then `c * c * 2` would be zero, by `zero_mul : 0 * a = 0`. But it
is one, by `c_norm : c * c * 2 = 1`.

Type `≠` as `\\ne`.
"

namespace QI

/-- The number $c = 1/\sqrt{2}$ is not zero. -/
Statement c_ne_zero : c ≠ 0 := by
  Hint "The goal says that two numbers are different. Assume that they are equal: `intro h`."
  intro h
  Hint "The goal is `False`. The contradiction will be `0 = 1`. Apply the fact that says this is impossible."
  Hint (hidden := true) "Type `apply zero_ne_one`."
  apply zero_ne_one
  Hint "Now derive `0 = 1` from `{h}`. Write the `1` as `c * c * 2` with `← c_norm`, put `0` for `c` with `{h}`, and remove the products with zero."
  Hint (hidden := true) "Type `rw [← c_norm, {h}, zero_mul, zero_mul]`."
  Branch
    rw [← c_norm]
    Hint "The next rule is `{h}`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [{h}]`."
    rw [h]
    Hint "The next rule is `zero_mul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [zero_mul]`."
    rw [zero_mul]
    Hint "The next rule is `zero_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [zero_mul]`."
    rw [zero_mul]
  rw [← c_norm, h, zero_mul, zero_mul]

end QI

Conclusion "This is a proof by contradiction in three moves: assume the equation, choose the impossible statement to aim at, and derive it."

NewTheorem QI.one_ne_zero QI.zero_ne_one QI.zero_mul

open QI
