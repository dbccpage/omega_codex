import Game.Levels.MPS.L08_Step

World "MPS"
Level 9
Title "The transfer matrix"

Introduction "
The transfer matrix of a tensor is $E = \\sum_s A_s \\otimes \\overline{A_s}$, the bar denoting `conj`:

`E_def : E A = ∑ s, A s ⊗ conj (A s)`

`wsum n f` is the sum of `f w` over all configurations `w` of a chain of `n` sites. The
empty chain has one configuration: `wsum_zero : wsum 0 f = f []`. You will also need
`conj_one : conj 1 = 1`.

If `f` factorises as (first site) times (rest of the chain), the sum over $n + 1$ sites
factorises too:

`wsum_succ_mul h n : wsum (n + 1) f = (∑ s, g s) * wsum n f`

where `h` is a proof of `f (s :: w) = g s * f w` for all `s` and `w`. The last level,
`dbl_cons A`, is such a proof.
"

namespace QI

/-- The double layer summed over all configurations of $n$ sites is the $n$-th power of the transfer matrix. -/
Statement dbl_sum {d D : Nat} (A : Fin d → Mat D) (n : Nat) : wsum n (dbl A) = E A ^ n := by
  Hint (hidden := true) "Induction on the length `n` of the chain."
  Hint (hidden := true) "Type `induction n with n ih`."
  induction n with n ih
  Hint "The empty chain. Use `wsum_zero`, unfold the double layer and the empty product `wprod A []`, and use `conj_one`."
  Hint (hidden := true) "Type `rw [wsum_zero, dbl_def, wprod_nil, conj_one]`."
  Branch
    rw [wsum_zero]
    Hint "The next rule is `dbl_def`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [dbl_def]`."
    rw [dbl_def]
    Hint "The next rule is `wprod_nil`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [wprod_nil]`."
    rw [wprod_nil]
    Hint "The next rule is `conj_one`, the last of this step."
    Hint (hidden := true) "Type `rw [conj_one]`."
    rw [conj_one]
  rw [wsum_zero, dbl_def, wprod_nil, conj_one]
  Hint (hidden := true) "Both sides are the identity: `one_kron_one` on the left, `pow_zero` on the right."
  rw [one_kron_one, pow_zero]
  Hint "Split off the first site: `rw [wsum_succ_mul (dbl_cons A)]`."
  rw [wsum_succ_mul (dbl_cons A)]
  Hint "Use `ih`, and compare with the definitions of the power and of `E`."
  Hint (hidden := true) "Type `rw [ih, pow_succ', E_def]`."
  Branch
    rw [ih]
    Hint "The next rule is `pow_succ'`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [pow_succ']`."
    rw [pow_succ']
    Hint "The next rule is `E_def`, the last of this step."
    Hint (hidden := true) "Type `rw [E_def]`."
    rw [E_def]
  rw [ih, pow_succ', E_def]

end QI

Conclusion "A sum over $d^n$ configurations has become the $n$-th power of one $D^2 \\times D^2$ matrix."

NewDefinition QI.E QI.wsum
NewTheorem QI.E_def QI.wsum_zero QI.wsum_succ_mul QI.conj_one QI.dbl_cons

open QI
