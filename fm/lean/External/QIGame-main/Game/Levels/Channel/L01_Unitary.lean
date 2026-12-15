import Game.Levels.TwoQubit

World "Channel"
Level 1
Title "Unitary evolution keeps the trace"

Introduction "
The state of a quantum system is a density operator $\\rho$, and its trace is the total
probability, one. Under a unitary $U$ the state becomes $U\\rho U^\\dagger$.

The trace is cyclic, $\\operatorname{tr}(AB) = \\operatorname{tr}(BA)$:

`trace_mul_comm : trace (A * B) = trace (B * A)`

The rule exchanges two factors. Lean reads `U * ρ * Uᴴ` as `(U * ρ) * Uᴴ`, so the rule moves
`Uᴴ` to the front.
"

namespace QI

/-- Unitary evolution preserves the trace. -/
Statement unitary_trace {n : Nat} (U ρ : Mat n) (h : Uᴴ * U = 1) : trace (U * ρ * Uᴴ) = trace ρ := by
  Hint "Move `Uᴴ` to the front with `trace_mul_comm`, then bring `Uᴴ` and `U` together with `← mul_assoc`."
  Hint (hidden := true) "Type `rw [trace_mul_comm, ← mul_assoc]`."
  Branch
    rw [trace_mul_comm]
    Hint "The next rule is `← mul_assoc`, the last of this step."
    Hint (hidden := true) "Type `rw [← mul_assoc]`."
    rw [← mul_assoc]
  rw [trace_mul_comm, ← mul_assoc]
  Hint "The goal contains `Uᴴ * U`. Use the assumption `h`."
  rw [h]
  Hint "What is left is `trace (1 * ρ) = trace ρ`. The factor `1` is routine: use the tool of Two-Qubit World."
  tidy

end QI

Conclusion "The probabilities add up to one before and after the evolution."

NewTheorem QI.trace_mul_comm

open QI
