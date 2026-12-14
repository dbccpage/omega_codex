import Game.Levels.Induction.L02_Append

World "Induction"
Level 3
Title "Powers"

Introduction "
The power $A^n$ of a matrix is defined step by step as well:

`pow_zero : A ^ 0 = 1`

`pow_succ' : A ^ (n + 1) = A * A ^ n`

Induction on a number $m$ has the cases $0$ and $m + 1$. Two facts about adding numbers
are needed to bring the exponent into the right form:

`Nat.zero_add : 0 + n = n`

`succ_add : (m + 1) + n = (m + n) + 1`
"

namespace QI

/-- Exponents add: $A^{m+n} = A^m A^n$. -/
Statement pow_add {k : Nat} (A : Mat k) (m n : Nat) : A ^ (m + n) = A ^ m * A ^ n := by
  Hint "Induction on `m`: `induction m with m ih`."
  induction m with m ih
  Hint "The case `0`. Simplify the exponent with `Nat.zero_add`, and use `pow_zero`."
  Hint (hidden := true) "Type `rw [Nat.zero_add, pow_zero]`."
  Branch
    rw [Nat.zero_add]
    Hint "The next rule is `pow_zero`, the last of this step."
    Hint (hidden := true) "Type `rw [pow_zero]`."
    rw [pow_zero]
  rw [Nat.zero_add, pow_zero]
  tidy
  Hint "The case `m + 1`. Bring the exponent to the form `(m + n) + 1` with `succ_add`."
  Hint (hidden := true) "Type `rw [succ_add]`."
  rw [succ_add]
  Hint "Unfold one step of the power on each side with `pow_succ'`, then use `ih`."
  Hint (hidden := true) "Type `rw [pow_succ', pow_succ', ih]`."
  Branch
    rw [pow_succ']
    Hint "The next rule is `pow_succ'`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [pow_succ']`."
    rw [pow_succ']
    Hint "The next rule is `ih`, the last of this step."
    Hint (hidden := true) "Type `rw [ih]`."
    rw [ih]
  rw [pow_succ', pow_succ', ih]
  rw [mul_assoc]

end QI

NewTheorem QI.pow_zero QI.pow_succ' Nat.zero_add QI.succ_add QI.wprod_append

open QI
