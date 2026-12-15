import Game.Levels.Channel.L01_Unitary

World "Channel"
Level 2
Title "Kraus operators"

Introduction "
The general evolution of a state is a sum of such terms, with operators that need not be
unitary. Take a sum of two terms, $\\rho \\mapsto K\\rho K^\\dagger + L\\rho L^\\dagger$; a channel may have more.
The total probability is kept when $K^\\dagger K + L^\\dagger L = 1$.

The trace of a sum is the sum of the traces, $\\operatorname{tr}(A + B) = \\operatorname{tr} A + \\operatorname{tr} B$:

`trace_add : trace (A + B) = trace A + trace B`

One remark on `rw`. Lean looks for the first place where a rule fits, and that place
decides what the letters of the rule stand for. After the first term has been cycled, a
second `trace_mul_comm` would fit the first term again and cycle it back. To use the rule
elsewhere, say what its first letter stands for: in `trace_mul_comm (L * ρ)` the `A` of the
rule is `L * ρ`, and Lean finds `B` by itself.

Once the letters are fixed, `rw` replaces every copy of that expression in the goal, not
only the first. A different expression of the same shape needs the rule a second time.

Type `ρ` as `\\rho`, or click it in the Symbols tab of the inventory.
"

namespace QI

/-- A map with two Kraus operators preserves the trace when $K^\dagger K + L^\dagger L = 1$. -/
Statement kraus_trace {n : Nat} (K L ρ : Mat n) (h : Kᴴ * K + Lᴴ * L = 1) :
    trace (K * ρ * Kᴴ + L * ρ * Lᴴ) = trace ρ := by
  Hint "Split the trace of the sum with `trace_add` and cycle both terms. For the second term, tell `trace_mul_comm` its first factor, as the introduction explains."
  Hint (hidden := true) "Type `rw [trace_add, trace_mul_comm, trace_mul_comm (L * ρ)]`."
  Branch
    rw [trace_add]
    Hint "The next rule is `trace_mul_comm`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [trace_mul_comm]`."
    rw [trace_mul_comm]
    Hint "The next rule is `trace_mul_comm (L * ρ)`, the last of this step."
    Hint (hidden := true) "Type `rw [trace_mul_comm (L * ρ)]`."
    rw [trace_mul_comm (L * ρ)]
  rw [trace_add, trace_mul_comm, trace_mul_comm (L * ρ)]
  rw [← mul_assoc, ← mul_assoc]
  Hint "Now go backwards: join the two traces with `← trace_add`, and factor out `ρ` with `← add_mul`."
  rw [← trace_add, ← add_mul]
  rw [h]
  tidy

end QI

Conclusion "
$K$ and $L$ are called Kraus operators. A map of this form sends positive operators to
positive operators, and it still does so when it acts on one part of a larger system and
leaves the rest alone: it is completely positive. With the condition
$K^\\dagger K + L^\\dagger L = 1$ it is a quantum channel. Matrix Product State World treats a sum
over any number of operators.
"

NewTheorem QI.trace_add QI.unitary_trace

open QI
