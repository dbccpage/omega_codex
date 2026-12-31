import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FiniteOrderGL2.NilpotentPowers

namespace PadicSections
namespace G
open Matrix

variable {K : Type} [Field K]

theorem eq_smul_one_of_pow_eq_one_of_double_eigenvalue [CharZero K] (x : Matrix (Fin 2) (Fin 2) K) (a : K)
    (htr : x 0 0 + x 1 1 = a + a) (hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 = a * a)
    (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) : x = a • (1 : Matrix (Fin 2) (Fin 2) K) := by
  set N := x - a • (1 : Matrix (Fin 2) (Fin 2) K) with hNdef
  have hN : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hNdef, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
    · linear_combination (-1 : K) * hdet + x 0 0 * htr
    · linear_combination x 0 1 * htr
    · linear_combination x 1 0 * htr
    · linear_combination (-1 : K) * hdet + x 1 1 * htr
  have hxN : x = a • (1 : Matrix (Fin 2) (Fin 2) K) + N := by rw [hNdef]; abel
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hp := smul_one_add_pow_succ_of_mul_self_eq_zero a N hN k
  rw [← hxN, hx] at hp
  set c : K := (k + 1 : K) * a ^ k
  have e00 := congrFun (congrFun hp 0) 0
  have e01 := congrFun (congrFun hp 0) 1
  have e10 := congrFun (congrFun hp 1) 0
  have e11 := congrFun (congrFun hp 1) 1
  simp [Matrix.one_apply] at e00 e01 e10 e11
  have htrN : N 0 0 + N 1 1 = 0 := by
    simp [hNdef, Matrix.sub_apply, Matrix.one_apply]; linear_combination htr
  have hc0 : c * N 0 0 = 0 := by
    have h2 : (2 : K) * (c * N 0 0) = 0 := by linear_combination e11 - e00 + c * htrN
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h two_ne_zero
    · exact h
  have ha : a ^ (k + 1) = 1 := by linear_combination -e00 - hc0
  have ha0 : a ≠ 0 := by
    rintro rfl; simp at ha
  have hcne : c ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast Nat.succ_ne_zero k
    · exact pow_ne_zero _ ha0
  have hN0 : N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · exact (mul_eq_zero.1 hc0).resolve_left hcne
    · exact e01.resolve_left hcne
    · exact e10.resolve_left hcne
    · have : c * N 1 1 = 0 := by linear_combination -e11 - ha
      exact (mul_eq_zero.1 this).resolve_left hcne
  rw [hxN, hN0, add_zero]

end G
end PadicSections
