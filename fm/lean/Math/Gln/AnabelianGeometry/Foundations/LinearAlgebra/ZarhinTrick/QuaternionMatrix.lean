import Mathlib

namespace PadicSections.G

theorem exists_transpose_mul_self_eq_neg_one_of_four_squares {R : Type} [CommRing R] (a b c d : R) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    ∃ I : Matrix (Fin 4) (Fin 4) R, I.transpose * I = -1 := by
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;>
    first | linear_combination h | ring

end PadicSections.G
