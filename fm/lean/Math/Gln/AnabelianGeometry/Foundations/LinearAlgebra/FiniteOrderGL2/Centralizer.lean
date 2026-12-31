import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FiniteOrderGL2.Diagonalization

namespace PadicSections
namespace G
open Matrix

variable {K : Type} [Field K]

theorem matrix_two_conj_pow (P D : Matrix (Fin 2) (Fin 2) K) (hP : IsUnit P) (k : ℕ) :
    (P * D * P⁻¹) ^ k = P * D ^ k * P⁻¹ := by
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).1 hP)
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).1 hP)
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * D ^ k * P⁻¹ * (P * D * P⁻¹) = P * D ^ k * (P⁻¹ * P) * D * P⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = P * (D ^ k * D) * P⁻¹ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem exists_conj_diagonal_of_commute (x P : Matrix (Fin 2) (Fin 2) K) (hP : IsUnit P) (a b : K) (hab : a ≠ b)
    (hxP : x * P = P * Matrix.diagonal ![a, b]) (A : Matrix (Fin 2) (Fin 2) K)
    (hA : A * x = x * A) : ∃ α β : K, A = P * Matrix.diagonal ![α, β] * P⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hd
  set A' := P⁻¹ * A * P with hA'
  set D := Matrix.diagonal ![a, b] with hD
  have hx : x = P * D * P⁻¹ := by
    rw [← hxP, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hcomm : A' * D = D * A' := by
    have e1 : P⁻¹ * x * P = D := by rw [Matrix.mul_assoc, hxP, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    calc A' * D = P⁻¹ * (A * x) * P := by
          rw [← e1, hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P⁻¹, h2, Matrix.one_mul]
      _ = P⁻¹ * (x * A) * P := by rw [hA]
      _ = D * A' := by
          rw [← e1, hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P⁻¹, h2, Matrix.one_mul]
  have e01 := congrFun (congrFun hcomm 0) 1
  have e10 := congrFun (congrFun hcomm 1) 0
  simp [hD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at e01 e10
  have z01 : A' 0 1 = 0 := by
    have : (b - a) * A' 0 1 = 0 := by linear_combination e01
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hab))
  have z10 : A' 1 0 = 0 := by
    have : (a - b) * A' 1 0 = 0 := by linear_combination e10
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)
  refine ⟨A' 0 0, A' 1 1, ?_⟩
  have hA'd : A' = Matrix.diagonal ![A' 0 0, A' 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, z01, z10]
  rw [← hA'd, hA']
  simp only [← Matrix.mul_assoc]; rw [h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]

end G
end PadicSections
