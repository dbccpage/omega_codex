import Game.Levels.Channel.L04_DephaseTrace

World "Channel"
Level 5
Title "Coherences go, populations stay"

Introduction "
A state of a qubit is $\\rho = \\frac{1}{2}(1 + xX + yY + zZ)$ with real numbers $x$, $y$, $z$, the
Bloch vector, of length at most one. Its diagonal part, the populations of $|0\\rangle$ and $|1\\rangle$,
is made of $1$ and $Z$, or equally of the two projectors. Its off-diagonal part, the
coherence between $|0\\rangle$ and $|1\\rangle$, is made of $X$ and $Y$. What does dephasing do to $X$, and
what to $P_0$?

A bit flip exchanges the two projectors,

`X_mul_P0 : X * P0 = P1 * X` and `X_mul_P1 : X * P1 = P0 * X`,

and the projectors are orthogonal,

`P0_mul_P1 : P0 * P1 = 0` and `P1_mul_P0 : P1 * P0 = 0`.

Products and sums with zero will appear. Removing them is routine, the work of `tidy`; by
hand the rules are `zero_mul : 0 * A = 0` and `add_zero : A + 0 = A`.
"

namespace QI

/-- Dephasing sends $X$ to zero and leaves $P_0$ unchanged. -/
Statement dephase_acts : dephase X = 0 ∧ dephase P0 = P0 := by
  constructor
  Hint (hidden := true) "First `X`. Unfold the definition of `dephase`."
  rw [dephase_def]
  Hint "The goal is `P0 * X * P0 + P1 * X * P1 = 0`. In each term move `X` past the projector on its right. `mul_assoc` regroups the first term so that `X_mul_P0` fits, and then the second, where `X_mul_P1` fits."
  Hint (hidden := true) "Type `rw [mul_assoc, X_mul_P0, mul_assoc, X_mul_P1]`."
  Branch
    rw [mul_assoc]
    Hint "The next rule is `X_mul_P0`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [X_mul_P0]`."
    rw [X_mul_P0]
    Hint "The next rule is `mul_assoc`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [mul_assoc]`."
    rw [mul_assoc]
    Hint "The next rule is `X_mul_P1`, the last of this step."
    Hint (hidden := true) "Type `rw [X_mul_P1]`."
    rw [X_mul_P1]
  rw [mul_assoc, X_mul_P0, mul_assoc, X_mul_P1]
  rw [← mul_assoc, ← mul_assoc]
  Hint "Orthogonal projectors multiply to zero."
  Hint (hidden := true) "Type `rw [P0_mul_P1, P1_mul_P0]`."
  Branch
    rw [P0_mul_P1]
    Hint "The next rule is `P1_mul_P0`, the last of this step."
    Hint (hidden := true) "Type `rw [P1_mul_P0]`."
    rw [P1_mul_P0]
  rw [P0_mul_P1, P1_mul_P0]
  tidy
  rw [dephase_def]
  Hint "The goal is `P0 * P0 * P0 + P1 * P0 * P1 = P0`. The first term needs `P0_sq` twice. The second contains `P1 * P0`, which is zero."
  rw [P0_sq, P0_sq, P1_mul_P0]
  tidy

end QI

Conclusion "
In the same way `dephase P1 = P1`, and $Y$ has no diagonal entries either, so
`dephase Y = 0`. Now $1$ is $P_0 + P_1$, and $Z$ is $P_0$ minus $P_1$, since $Z$ acts as $+1$ on
$|0\\rangle$ and as $-1$ on $|1\\rangle$. Dephasing is linear, so `dephase 1 = 1` and `dephase Z = Z`.
(These four cases are said in words; you proved $X$ and $P_0$.) So dephasing sends
$\\frac{1}{2}(1 + xX + yY + zZ)$ to $\\frac{1}{2}(1 + zZ)$: the
populations stay and the coherences go. The superposition $(|0\\rangle + |1\\rangle)/\\sqrt{2}$ becomes an equal
mixture of $|0\\rangle$ and $|1\\rangle$.
"

NewTheorem QI.X_mul_P0 QI.X_mul_P1 QI.P0_mul_P1 QI.P1_mul_P0 QI.zero_mul QI.add_zero QI.dephase_trace

open QI
