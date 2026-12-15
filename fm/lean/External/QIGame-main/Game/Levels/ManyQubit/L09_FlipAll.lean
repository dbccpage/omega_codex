import Game.Levels.ManyQubit.L08_GHZ

World "ManyQubit"
Level 8
Title "A flip of every qubit"

Introduction "
`tpow X n` flips every qubit. For three qubits it is the $X \\otimes X \\otimes X$ of Stabilizer Code
World, which commuted with both checks (level 8 there). It meets a check on two qubits, so two signs appear and
cancel. The rule for one of them is

`tpow_anti_site hi h : tpow A n * site n i B = -(site n i B * tpow A n)`,

where `hi : i ≤ n` says that $i$ is a qubit of the register and `h : A * B = -(B * A)` says
that $A$ and $B$ anticommute. For $A = X$ and $B = Z$ the second is `X_mul_Z` from Pauli
World. So for a qubit whose condition is `hi`, the rule to use is
`tpow_anti_site hi X_mul_Z`.
"

namespace QI

/-- A flip of every qubit commutes with every neighbour check. -/
Statement X_all_comm_check {n i : Nat} (h : i + 1 ≤ n) :
    tpow X n * (site n i Z * site n (i + 1) Z) = site n i Z * site n (i + 1) Z * tpow X n := by
  Hint (strict := true) (hidden := true) "State under the name `h2` that qubit `i` is in the register."
  Hint (strict := true) (hidden := true) "Type `have h2 : i ≤ n`."
  have h2 : i ≤ n
  omega
  Hint "Bring `tpow X n` next to the first `Z` by regrouping, pass it through with `tpow_anti_site {h2} X_mul_Z`, move the sign out of the product, and regroup."
  Hint (hidden := true) "Type `rw [← mul_assoc, tpow_anti_site {h2} X_mul_Z, neg_mul, mul_assoc]`."
  Branch
    rw [← mul_assoc]
    Hint "The next rule is `tpow_anti_site {h2} X_mul_Z`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [tpow_anti_site {h2} X_mul_Z]`."
    rw [tpow_anti_site h2 X_mul_Z]
    Hint "The next rule is `neg_mul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [neg_mul]`."
    rw [neg_mul]
    Hint "The next rule is `mul_assoc`, the last of this step."
    Hint (hidden := true) "Type `rw [mul_assoc]`."
    rw [mul_assoc]
  rw [← mul_assoc, tpow_anti_site h2 X_mul_Z, neg_mul, mul_assoc]
  Hint "Now `tpow X n` stands before the second `Z`, on qubit `i + 1`, whose condition is `h`. Pass it through with the same rule. This time the new sign stands in the right factor of a product, so `mul_neg` moves it out; it cancels the first. Finish by regrouping the left side."
  rw [tpow_anti_site h X_mul_Z, mul_neg, neg_neg, ← mul_assoc]

end QI

Conclusion "An operator that commutes with every check sends code states to code states."

NewTheorem QI.tpow_anti_site QI.check_GHZ

open QI
