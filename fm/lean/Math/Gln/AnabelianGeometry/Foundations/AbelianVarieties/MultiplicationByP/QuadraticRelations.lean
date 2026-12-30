import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.IntegerVectorsInjective

noncomputable section

open Classical

namespace PadicSections.G.Mv

section
variable (n N : ℕ)

theorem key_integer_vector_zero_eq_or (m : ℤ) (t : Fin n ⊕ (Fin N ⊕ Fin 3)) :
    KeyIntegerVector n N m t 0 = m ∨ KeyIntegerVector n N m t 0 = 1 ∨ KeyIntegerVector n N m t 0 = -1 := by
  rcases t with i | j | t
  · left; simp [KeyIntegerVector]
  · right; left; simp [KeyIntegerVector]
  · fin_cases t <;> simp [KeyIntegerVector]

theorem sum_coeff_mul_exponentVector_zero (m P : ℤ) (hN : (N : ℤ) = m ^ 2 * n) (hP : 2 * P = m * n * (m - 1)) :
    ∑ t, BlockCoefficientFunction n N P t * KeyIntegerVector n N m t 0 = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, KeyIntegerVector, BlockCoefficientFunction]
  linear_combination hP - hN

theorem sum_coeff_mul_exponentVector_zero_sq (m P : ℤ) (hN : (N : ℤ) = m ^ 2 * n) :
    ∑ t, BlockCoefficientFunction n N P t * KeyIntegerVector n N m t 0 ^ 2 = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, KeyIntegerVector, BlockCoefficientFunction]
  linear_combination -hN

theorem sum_coeff_mul_exponentVector_cross (m P : ℤ) (j : Fin (n + N + 1)) :
    ∑ t, BlockCoefficientFunction n N P t * (KeyIntegerVector n N m t 0 * KeyIntegerVector n N m t j.succ) = 0 := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, KeyIntegerVector, BlockCoefficientFunction,
    Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, BlockRelationVector, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  simp only [one_mul, neg_one_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end

end PadicSections.G.Mv
