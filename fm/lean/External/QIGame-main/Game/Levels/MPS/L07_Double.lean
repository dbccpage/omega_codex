import Game.Levels.MPS.L06_Canonical

World "MPS"
Level 7
Title "The double layer"

Introduction "
The weight of a configuration is its amplitude times the complex conjugate:

`prob_def : prob A w = amp A w * conj (amp A w)`

`conj` is complex conjugation, of a number or of a matrix entry by entry (without
transposing), and `trace_conj : trace (conj M) = conj (trace M)`.

A product of two traces is the trace of a tensor product, as you saw in Two-Qubit World:
`trace_kron : trace (A ⊗ B) = trace A * trace B`. The weight is therefore a single trace,
of the double layer

`dbl_def : dbl A w = wprod A w ⊗ conj (wprod A w)`
"

namespace QI

/-- The weight of a configuration is the trace of its double layer. -/
Statement prob_eq {d D : Nat} (A : Fin d → Mat D) (w : List (Fin d)) : prob A w = trace (dbl A w) := by
  Hint "Unfold the three definitions: `prob`, `dbl` and `amp`."
  Hint (hidden := true) "Type `rw [prob_def, dbl_def, amp_def]`."
  Branch
    rw [prob_def]
    Hint "The next rule is `dbl_def`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [dbl_def]`."
    rw [dbl_def]
    Hint "The next rule is `amp_def`, the last of this step."
    Hint (hidden := true) "Type `rw [amp_def]`."
    rw [amp_def]
  rw [prob_def, dbl_def, amp_def]
  Hint "Split the trace of the tensor product, then move `conj` out of the trace."
  Hint (hidden := true) "Type `rw [trace_kron, trace_conj]`."
  Branch
    rw [trace_kron]
    Hint "The next rule is `trace_conj`, the last of this step."
    Hint (hidden := true) "Type `rw [trace_conj]`."
    rw [trace_conj]
  rw [trace_kron, trace_conj]

end QI

Conclusion "The squared modulus of an amplitude has become linear in the double layer. This is what makes norms of matrix product states computable."

NewDefinition QI.prob QI.dbl QI.conj
NewTheorem QI.prob_def QI.dbl_def QI.trace_conj QI.canonical

open QI
