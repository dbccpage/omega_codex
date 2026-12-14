import Game.Levels.TwoQubit.L03_PauliString

World "TwoQubit"
Level 4
Title "The trace factorises"

Introduction "
The trace of an operator is written `trace A`. On a tensor product it factorises, $\\operatorname{tr}(A \\otimes B) = \\operatorname{tr} A \\, \\operatorname{tr} B$:

`trace_kron : trace (A ⊗ B) = trace A * trace B`

In a tensor diagram, closing both wires of $A \\otimes B$ gives two separate loops.
"

namespace QI

/-- The trace of a product of tensor products factorises over the sites. -/
Statement trace_kron_mul (A B C D : Op) :
    trace ((A ⊗ B) * (C ⊗ D)) = trace (A * C) * trace (B * D) := by
  Hint "Bring the product into the form of a single tensor product, then use `trace_kron`."
  rw [kron_mul, trace_kron]

end QI

Conclusion "
This identity is the reason the squared norm of a translation-invariant matrix product
state on a ring is the trace of a power of its transfer matrix, as you will prove in Matrix Product State World.
"

NewTheorem QI.trace_kron
NewDefinition QI.trace

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
