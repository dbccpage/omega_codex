import Game.Levels.MPS.L09_Transfer

World "MPS"
Level 10
Title "The squared norm of a matrix product state"

Introduction "
The squared norm of the state on a ring of $n$ sites is the sum of the weights of all
configurations. Two more rules for sums over configurations:

`trace_wsum : trace (wsum n f) = wsum n fun w => trace (f w)`

Here `fun w => trace (f w)` is Lean's way of writing the function that sends a
configuration `w` to `trace (f w)`. You will see it in the goal; you never have to type it.

`wsum_congr : (∀ w, f w = g w) → wsum n f = wsum n g`: two sums over configurations agree
when their terms agree for every `w`.
"

namespace QI

/-- The squared norm of a matrix product state on a ring of $n$ sites is the trace of the $n$-th power of its transfer matrix. -/
Statement norm_sq {d D : Nat} (A : Fin d → Mat D) (n : Nat) : wsum n (prob A) = trace (E A ^ n) := by
  Hint (hidden := true) "Rewrite the power of `E` with the last level, `dbl_sum`, read from right to left."
  rw [← dbl_sum]
  Hint (hidden := true) "Move the trace inside the sum over configurations with `trace_wsum`."
  rw [trace_wsum]
  Hint (hidden := true) "Both sides are sums over configurations. They agree when their terms do: apply `wsum_congr`."
  apply wsum_congr
  Hint (hidden := true) "What is asked for, for every `w`, is level 7."
  exact prob_eq A

end QI

Conclusion "
You have proved the basic formula of the subject: $\\langle \\psi | \\psi \\rangle = \\operatorname{tr} E^n$. A sum with
exponentially many terms is evaluated by multiplying $n$ copies of one matrix. Since
$\\operatorname{tr} E^n$ is the sum of the $n$-th powers of the eigenvalues of $E$, a long chain is governed
by the eigenvalues of largest modulus, whose contributions can add or partly cancel. For
the GHZ tensor of level 5 the eigenvalues of $E$ are $1, 1, 0, 0$ and the squared norm
is 2 for every chain of at least one site.
"

NewTheorem QI.trace_wsum QI.wsum_congr QI.dbl_sum

open QI
