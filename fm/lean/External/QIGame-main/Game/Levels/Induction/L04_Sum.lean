import Game.Levels.Induction.L03_Pow

World "Induction"
Level 4
Title "A sum over an index"

Introduction "
The sum of $f_s$ over all values of the index $s$ is written `∑ s, f s`. Type `∑` as
`\\sum`. A sum ends where a `+` begins: `∑ s, f s + B` means `(∑ s, f s) + B`. Products
belong to the term of the sum, and a sum used as a factor needs brackets.

A common factor can be taken out of a sum, on either side:

`finSum_mul : (∑ s, f s) * B = ∑ s, f s * B`

`mul_finSum : B * (∑ s, f s) = ∑ s, B * f s`

The trace is cyclic, $\\operatorname{tr}(AB) = \\operatorname{tr}(BA)$: `trace_mul_comm : trace (A * B) = trace (B * A)`.
"

namespace QI

/-- A common factor leaves the sum, and the trace moves it to the other side. -/
Statement {d D : Nat} (A : Fin d → Mat D) (M : Mat D) : trace (∑ s, A s * M) = trace (M * (∑ s, A s)) := by
  Hint "Take the factor `M` out of the sum. The rule `finSum_mul` is used from right to left."
  Hint (hidden := true) "Type `rw [← finSum_mul]`."
  rw [← finSum_mul]
  Hint "Now use cyclicity of the trace."
  Hint (hidden := true) "Type `rw [trace_mul_comm]`."
  rw [trace_mul_comm]

end QI

NewDefinition QI.finSum
NewTheorem QI.finSum_mul QI.mul_finSum QI.trace_mul_comm QI.pow_add

open QI
