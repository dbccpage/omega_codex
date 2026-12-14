import Game.Levels.Induction.L05_Congr

World "Induction"
Level 6
Title "One operator on every qubit"

Introduction "
A register of qubits is built one qubit at a time, as a chain is. `tpow A n` is the operator
$A$ on each of $n + 1$ sites, which physicists write $A \\otimes A \\otimes \\cdots \\otimes A$. The register is never
empty: $n$ counts the sites after the first.

`tpow_zero : tpow A 0 = A`

`tpow_succ : tpow A (n + 1) = tpow A n ⊗ A`

This is the first statement of the game about a register with a variable number of sites.
Induction on $n$ has
the cases \"one site\" and \"one site more\".
"

namespace QI

/-- Operators that act on every site multiply site by site. -/
Statement tpow_mul {k : Nat} (A B : Mat k) (n : Nat) : tpow A n * tpow B n = tpow (A * B) n := by
  Hint (hidden := true) "Do induction on `n`: first a register of one site, then one site more. Type `induction n with n ih`."
  induction n with n ih
  Hint (hidden := true) "One site. Unfold all three operators with `tpow_zero`. Type `rw [tpow_zero, tpow_zero, tpow_zero]`."
  Branch
    rw [tpow_zero]
    Hint (hidden := true) "Go on with `tpow_zero`. Type `rw [tpow_zero]`."
    rw [tpow_zero]
    Hint (hidden := true) "Go on with `tpow_zero`. Type `rw [tpow_zero]`."
    rw [tpow_zero]
  rw [tpow_zero, tpow_zero, tpow_zero]
  Hint "One site more. Unfold all three operators with `tpow_succ`."
  Hint (hidden := true) "Type `rw [tpow_succ, tpow_succ, tpow_succ]`."
  Branch
    rw [tpow_succ]
    Hint "The next rule is `tpow_succ`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [tpow_succ]`."
    rw [tpow_succ]
    Hint "The next rule is `tpow_succ`, the last of this step."
    Hint (hidden := true) "Type `rw [tpow_succ]`."
    rw [tpow_succ]
  rw [tpow_succ, tpow_succ, tpow_succ]
  rw [kron_mul, ih]

end QI

Conclusion "With $A = B = X$ the right side is `tpow (X * X) n`, that is `tpow 1 n`, the identity on every site. Flipping every qubit twice does nothing, whatever the size of the register."

NewDefinition QI.tpow
NewTheorem QI.tpow_zero QI.tpow_succ QI.sum_cyclic

open QI
