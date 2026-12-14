import Game.Levels.MPS.L07_Double

World "MPS"
Level 8
Title "One site of the double layer"

Introduction "
Conjugation respects products, `conj_mul : conj (A * B) = conj A * conj B`, with the
factors in the same order because nothing is transposed.

With the mixed-product rule `kron_mul` of Two-Qubit World, the double layer of a chain
splits into the double layer of its first site times that of the rest.
"

namespace QI

/-- The double layer of a chain is the double layer of the first site times that of the rest. -/
Statement dbl_cons {d D : Nat} (A : Fin d → Mat D) (s : Fin d) (w : List (Fin d)) :
    dbl A (s :: w) = (A s ⊗ conj (A s)) * dbl A w := by
  Hint (hidden := true) "Unfold `dbl` on both sides and peel off the first site."
  rw [dbl_def, dbl_def, wprod_cons]
  Hint "Distribute `conj` over the product on the left. On the right stands a product of two tensor products: multiply it out site by site with the mixed-product rule."
  Hint (hidden := true) "Type `rw [conj_mul, kron_mul]`."
  Branch
    rw [conj_mul]
    Hint "The next rule is `kron_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [conj_mul, kron_mul]

end QI

NewTheorem QI.conj_mul QI.prob_eq

open QI
