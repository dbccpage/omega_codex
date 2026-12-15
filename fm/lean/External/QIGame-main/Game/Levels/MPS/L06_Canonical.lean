import Game.Levels.MPS.L05_GHZ

World "MPS"
Level 6
Title "The canonical form"

Introduction "
The matrices of a tensor also define a map on matrices, $M \\mapsto \\sum_s A_s M A_s^\\dagger$.

A tensor is in left-canonical form when $\\sum_s A_s^\\dagger A_s = 1$. You will show that the
map then preserves the trace. For complex matrices a map of this form is always
completely positive; a completely positive map that preserves the trace is a quantum
channel.

You proved the identity that does the work in Induction World:

`sum_cyclic : trace (∑ s, A s * M * B s) = trace ((∑ s, B s * A s) * M)`

Here the second family is the family of adjoints, $B_s = A_s^\\dagger$. State the identity for
this case with `have`, which keeps the goal readable, and apply `sum_cyclic`; Lean finds
the two families by comparing with what you stated. Type `ᴴ` as `\\^H` and `∑` as `\\sum`.
"

namespace QI

/-- For a tensor in left-canonical form the map $M \mapsto \sum_s A_s M A_s^\dagger$ preserves the trace. -/
Statement canonical {d D : Nat} (A : Fin d → Mat D) (hA : (∑ s, (A s)ᴴ * A s) = 1) (M : Mat D) :
    trace (∑ s, A s * M * (A s)ᴴ) = trace M := by
  Hint (strict := true) (hidden := true) "State the identity for this tensor as a fact `h`: the trace of `∑ s, A s * M * (A s)ᴴ` equals the trace of `(∑ s, (A s)ᴴ * A s) * M`. Keep the brackets around the sum on the right, so that `* M` stays outside it; without them Lean reads `M` into the sum, and the next step does not fit."
  Hint (strict := true) (hidden := true) "Type `have h : trace (∑ s, A s * M * (A s)ᴴ) = trace ((∑ s, (A s)ᴴ * A s) * M)`."
  have h : trace (∑ s, A s * M * (A s)ᴴ) = trace ((∑ s, (A s)ᴴ * A s) * M)
  Hint (hidden := true) "This goal is `sum_cyclic` with the adjoints `(A s)ᴴ` as the second family. Apply it. Type `apply sum_cyclic`."
  apply sum_cyclic
  rw [h, hA]
  tidy

end QI

Conclusion "The left-canonical condition on the tensor is the statement that its matrices are the Kraus operators of a channel."

NewTheorem QI.ghz_amp

open QI
