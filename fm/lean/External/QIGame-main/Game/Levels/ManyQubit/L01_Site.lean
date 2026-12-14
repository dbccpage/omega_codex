import Game.Levels.Induction

World "ManyQubit"
Level 1
Title "One qubit of many"

Introduction "
`site n i A` is the operator $A$ on qubit $i$ of the register and the identity on every
other qubit, $1 \\otimes \\cdots \\otimes A \\otimes \\cdots \\otimes 1$. Two rules:

`site_mul : site n i A * site n i B = site n i (A * B)`

`site_one : site n i 1 = 1`

What if $i$ is larger than $n$? There is no such qubit. But `i` is an ordinary natural
number, not an index bounded by `n`, so `site n i A` must have a value for every `i`, and
the definition chooses the identity. For a register of one qubit, `site 0 0 X` is `X`, and
`site 0 1 X` is `1`. Such a value is called a junk value: there is nothing it could
describe, and it was chosen for convenience. Keep it in mind; it returns in level 3.
"

namespace QI

/-- A bit flip on one qubit of a register squares to one. -/
Statement site_sq (n i : Nat) : site n i X * site n i X = 1 := by
  Hint "Multiply the two operators on qubit `i` with `site_mul`, simplify `X * X`, and use `site_one`."
  Hint (hidden := true) "Type `rw [site_mul, X_sq, site_one]`."
  Branch
    rw [site_mul]
    Hint "The next rule is `X_sq`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [X_sq]`."
    rw [X_sq]
    Hint "The next rule is `site_one`, the last of this step."
    Hint (hidden := true) "Type `rw [site_one]`."
    rw [site_one]
  rw [site_mul, X_sq, site_one]

end QI

Conclusion "No condition on $i$ was needed. For $i$ beyond the register the statement reads `1 * 1 = 1`, which is true as well."

NewDefinition QI.site
NewTheorem QI.site_mul QI.site_one

open QI
