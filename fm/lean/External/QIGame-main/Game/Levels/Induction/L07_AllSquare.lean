import Game.Levels.Induction.L06_AllSites

World "Induction"
Level 7
Title "A square on every qubit"

Introduction "
The identity on every qubit is the identity of the register:

`tpow_one : tpow 1 n = 1`

This rule is handed to you. It is proved by induction, as level 6 was: one site by
`tpow_zero`, one site more by `tpow_succ`, the induction hypothesis and `one_kron_one : 1 ⊗ 1 = 1`.

Now suppose an operator $A$ squares to one. Then so does $A$ on every site of a register,
whatever its size. The assumption is `h`. No induction is needed: level 6, `tpow_mul`, has
done it.
"

namespace QI

/-- If $A$ squares to one, so does $A$ on every site of a register. -/
Statement tpow_sq {k : Nat} (A : Mat k) (h : A * A = 1) (n : Nat) : tpow A n * tpow A n = 1 := by
  Hint "Use `tpow_mul` to move the square inside `tpow`, replace `A * A` with the assumption, and finish with `tpow_one`."
  Hint (hidden := true) "Type `rw [tpow_mul, h, tpow_one]`."
  Branch
    rw [tpow_mul]
    Hint "The next rule is `h`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [h]`."
    rw [h]
    Hint "The next rule is `tpow_one`, the last of this step."
    Hint (hidden := true) "Type `rw [tpow_one]`."
    rw [tpow_one]
  rw [tpow_mul, h, tpow_one]

end QI

Conclusion "You proved this for every operator that squares to one. The next level uses it."

NewTheorem QI.tpow_one QI.tpow_mul

open QI
