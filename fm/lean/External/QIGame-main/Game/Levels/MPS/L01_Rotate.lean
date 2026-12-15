import Game.Levels.Induction

World "MPS"
Level 1
Title "Translation invariance"

Introduction "
A matrix product state is given by a family $A$ of $D \\times D$ matrices, one for each value of
the physical index. $D$ is the bond dimension. A list of physical indices is a
configuration of the chain.

The notation is that of Induction World. `A : Fin d → Mat D` is the family of matrices, with
`A s` the matrix for the index value `s : Fin d`. `w : List (Fin d)` is a configuration.
`s :: w` is `w` with the site `s` put in front, `w ++ [s]` is `w` with `s` added at the
end, and `wprod A w` is the product of the matrices `A s` along `w`.

On a ring of sites the amplitude of a configuration $w = s_1 \\cdots s_n$ is the trace of the ordered
product along it, $\\operatorname{tr}(A_{s_1} \\cdots A_{s_n})$:

`amp_def : amp A w = trace (wprod A w)`

Moving the first site of a configuration to the end leaves the amplitude unchanged,
because the trace is cyclic, $\\operatorname{tr}(AB) = \\operatorname{tr}(BA)$, which is `trace_mul_comm : trace (A * B) = trace (B * A)`. This is the translation invariance of the state on a ring.
"

namespace QI

/-- Rotating a configuration around the ring does not change its amplitude. -/
Statement amp_rotate {d D : Nat} (A : Fin d → Mat D) (s : Fin d) (w : List (Fin d)) :
    amp A (s :: w) = amp A (w ++ [s]) := by
  Hint "Write both amplitudes as traces with `amp_def`."
  Hint (hidden := true) "Type `rw [amp_def, amp_def]`."
  Branch
    rw [amp_def]
    Hint "The next rule is `amp_def`, the last of this step."
    Hint (hidden := true) "Type `rw [amp_def]`."
    rw [amp_def]
  rw [amp_def, amp_def]
  Hint "Peel off `s` on the left with `wprod_cons` and move it to the back of the trace with `trace_mul_comm`."
  rw [wprod_cons, trace_mul_comm]
  Hint "On the right, split the joined chain with `wprod_append` from Induction World."
  Hint (hidden := true) "Type `rw [wprod_append]`."
  rw [wprod_append]
  Hint "The right side contains `wprod A [s]`. The list `[s]` is `s :: []`, a single site in front of the empty list. Reduce the product with the two rules of `wprod`, which leave `A s * 1`."
  Hint (hidden := true) "`wprod_cons` peels off the site and leaves `A s * wprod A []`; `wprod_nil` turns the product along the empty list into `1`."
  rw [wprod_cons, wprod_nil]
  Hint "The factor `1` is routine."
  tidy

end QI

Conclusion "The amplitude depends only on the configuration up to rotation of the ring."

NewDefinition QI.amp
NewTheorem QI.amp_def QI.sum_cyclic QI.trace_mul_comm

open QI
