import Game.Levels.ManyQubit.L02_FarCommute

World "ManyQubit"
Level 3
Title "The same qubit, and a junk value"

Introduction "
On one qubit, $X$ and $Z$ anticommute. On qubit $i$ of a register they should do the same.

Here the junk value matters. If $i$ is beyond the register, both `site n i X` and
`site n i Z` are `1`, and the statement would read `1 * 1 = -(1 * 1)`, which is false. So
the statement needs the condition that $i$ is a qubit of the register, $i \\le n$. The rule
that moves a sign out of `site` needs it for the same reason:

`site_neg h : site n i (-A) = -site n i A`, where `h : i ≤ n`.
"

namespace QI

/-- On a qubit of the register, a bit flip and a phase flip anticommute. -/
Statement same_anti {n i : Nat} (h : i ≤ n) : site n i X * site n i Z = -(site n i Z * site n i X) := by
  Hint "Multiply on qubit `i` on both sides with `site_mul`, exchange `X` and `Z` with `X_mul_Z`, and move the sign out with `site_neg h`."
  Hint (hidden := true) "Type `rw [site_mul, site_mul, X_mul_Z, site_neg h]`."
  Branch
    rw [site_mul]
    Hint "The next rule is `site_mul`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [site_mul]`."
    rw [site_mul]
    Hint "The next rule is `X_mul_Z`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [X_mul_Z]`."
    rw [X_mul_Z]
    Hint "The next rule is `site_neg h`, the last of this step."
    Hint (hidden := true) "Type `rw [site_neg h]`."
    rw [site_neg h]
  rw [site_mul, site_mul, X_mul_Z, site_neg h]

end QI

Conclusion "
When a Lean definition gives a junk value, some theorems about it hold everywhere and
others only where the definition means something. The conditions of a theorem tell you
which. Level 1 needed none; this level needs `i ≤ n`.
"

NewTheorem QI.site_neg QI.far_comm

open QI
