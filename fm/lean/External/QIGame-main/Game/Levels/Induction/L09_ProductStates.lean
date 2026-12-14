import Game.Levels.Induction.L08_FlipBack

World "Induction"
Level 9
Title "Product states of many qubits"

Introduction "
You have multiplied operators on a register and found an inverse. Now states. They are
built one site at a time, as `tpow` was in level 6. `kpow v n` is the product state with $v$ on each of
$n + 1$ sites; `kpow ket0 n` is $|00\\cdots0\\rangle$.

`kpow_zero : kpow v 0 = v`

`kpow_succ : kpow v (n + 1) = kpow v n ⊗ᵥ v`

An operator that acts on every site acts on such a state site by site.
"

namespace QI

/-- An operator on every site acts on a product state site by site. -/
Statement tpow_mulVec {k : Nat} (A : Mat k) (v : Vec k) (n : Nat) : tpow A n *ᵥ kpow v n = kpow (A *ᵥ v) n := by
  Hint (hidden := true) "Do induction on `n`: first a register of one site, then one site more. Type `induction n with n ih`."
  induction n with n ih
  Hint (hidden := true) "One site. Unfold the operator with `tpow_zero` and the two states with `kpow_zero`. Type `rw [tpow_zero, kpow_zero, kpow_zero]`."
  Branch
    rw [tpow_zero]
    Hint (hidden := true) "Go on with `kpow_zero`. Type `rw [kpow_zero]`."
    rw [kpow_zero]
    Hint (hidden := true) "Go on with `kpow_zero`. Type `rw [kpow_zero]`."
    rw [kpow_zero]
  rw [tpow_zero, kpow_zero, kpow_zero]
  Hint "One site more. Unfold with `tpow_succ` and `kpow_succ`."
  Hint (hidden := true) "Type `rw [tpow_succ, kpow_succ, kpow_succ]`."
  Branch
    rw [tpow_succ]
    Hint "The next rule is `kpow_succ`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [kpow_succ]`."
    rw [kpow_succ]
    Hint "The next rule is `kpow_succ`, the last of this step."
    Hint (hidden := true) "Type `rw [kpow_succ]`."
    rw [kpow_succ]
  rw [tpow_succ, kpow_succ, kpow_succ]
  rw [kron_mulVec, ih]

end QI

Conclusion "For example `tpow X n` sends $|00\\cdots0\\rangle$ to $|11\\cdots1\\rangle$."

NewDefinition QI.kpow QI.flipInv
NewTheorem QI.kpow_zero QI.kpow_succ

open QI
