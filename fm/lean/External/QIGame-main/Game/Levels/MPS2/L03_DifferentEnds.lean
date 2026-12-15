import Game.Levels.MPS2.L02_SameEnds

World "MPS2"
Level 3
Title "Different projectors at the two ends"

Introduction "
The other case: the projectors at the two ends are different and orthogonal. If
$QP = 0$, then

$\\operatorname{tr}(PBQ) = 0$.

The argument is that of the last level. At the end you need `trace_zero : trace 0 = 0`.
"

namespace QI

/-- If $QP = 0$, then $\operatorname{tr}(PBQ) = 0$. -/
Statement trace_diff {n : Nat} {P Q : Mat n} (h : Q * P = 0) (B : Mat n) : trace (P * B * Q) = 0 := by
  rw [trace_mul_comm, ← mul_assoc, h]
  tidy
  Hint "What is left is `trace 0 = 0`."
  rw [trace_zero]

end QI

Conclusion "For the GHZ tensor the two facts are `P1_mul_P0 : P1 * P0 = 0` and `P0_mul_P1 : P0 * P1 = 0`. Mind the order: `trace (P0 * B * P1)` is handled by `trace_diff P1_mul_P0`, and `trace (P1 * B * P0)` by `trace_diff P0_mul_P1`, because the factor at the back moves to the front and stands before the first."

NewTheorem QI.trace_same

open QI
