import Game.Levels.ManyQubit.L07_Syndrome

World "ManyQubit"
Level 7
Title "The GHZ state passes every check"

Introduction "
The GHZ state `ghzState n` is `c • (kpow ket0 n + kpow ket1 n)`, by `ghzState_def`. In both
terms all qubits agree, so every check should leave the state unchanged.

A sign in front of a state passes an operator:

`mulVec_neg : A *ᵥ (-v) = -(A *ᵥ v)`.
"

namespace QI

/-- Every neighbour check leaves the GHZ state unchanged. -/
Statement check_GHZ {n i : Nat} (h : i + 1 ≤ n) :
    (site n i Z * site n (i + 1) Z) *ᵥ ghzState n = ghzState n := by
  Hint (strict := true) (hidden := true) "Both qubits of the check must be in the register. State under the name `h2` that qubit `i` is, as in level 4."
  Hint (strict := true) (hidden := true) "Type `have h2 : i ≤ n`."
  have h2 : i ≤ n
  omega
  Hint "Unfold the state and let the operator pass the number and the sum, as in the last level of Induction World. Then let the two factors of the check act one after the other: `← mulVec_mulVec`, once for each term."
  rw [ghzState_def, mulVec_smul, mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec]
  Hint (hidden := true) "On `|00…0⟩` both factors of the check do nothing: use level 5, twice. Type `rw [Z_site_zeros, Z_site_zeros]`."
  Branch
    rw [Z_site_zeros]
    Hint (hidden := true) "Go on with `Z_site_zeros`. Type `rw [Z_site_zeros]`."
    rw [Z_site_zeros]
  rw [Z_site_zeros, Z_site_zeros]
  Hint "On `|11…1⟩` each factor gives a sign. The inner factor acts on qubit `i + 1`, so level 5 needs `h`. Its sign passes the outer operator by `mulVec_neg`. The outer factor acts on qubit `i` and needs `{h2}`. Then two signs cancel."
  Hint (hidden := true) "Type `rw [Z_site_ones h, mulVec_neg, Z_site_ones {h2}, neg_neg]`."
  Branch
    rw [Z_site_ones h]
    Hint "The next rule is `mulVec_neg`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [mulVec_neg]`."
    rw [mulVec_neg]
    Hint "The next rule is `Z_site_ones {h2}`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [Z_site_ones {h2}]`."
    rw [Z_site_ones h2]
    Hint "The next rule is `neg_neg`, the last of this step."
    Hint (hidden := true) "Type `rw [neg_neg]`."
    rw [neg_neg]
  rw [Z_site_ones h, mulVec_neg, Z_site_ones h2, neg_neg]

end QI

Conclusion "
Together with the last level of Induction World: the GHZ state of any number of qubits is
unchanged by every neighbour check and by a flip of all qubits. These operators commute:
the checks with one another because they are made of $Z$ alone, and with the flip of all
qubits by the next level. The GHZ state is the only state, up to a factor, that all of
them fix: the checks allow only $|00\\cdots0\\rangle$ and $|11\\cdots1\\rangle$, and the flip, which exchanges the
two, forces equal coefficients. It is a stabilizer state. (The uniqueness is said in
words.)
"

NewTheorem QI.mulVec_neg QI.syndrome_n

open QI
