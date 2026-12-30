import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FiniteOrderGL2.Centralizer

namespace PadicSections
namespace G
open Matrix

variable {K : Type} [Field K]

theorem diagonal_two_pow (α β : K) (k : ℕ) :
    (Matrix.diagonal ![α, β]) ^ k = Matrix.diagonal ![α ^ k, β ^ k] := by
  rw [Matrix.diagonal_pow]; congr 1; ext i; fin_cases i <;> simp

theorem trace_det_conj_diagonal (P : Matrix (Fin 2) (Fin 2) K) (hP : IsUnit P) (α β : K) :
    Matrix.trace (P * Matrix.diagonal ![α, β] * P⁻¹) = α + β ∧
      Matrix.det (P * Matrix.diagonal ![α, β] * P⁻¹) = α * β := by
  have hd := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    simp [Matrix.trace, Fin.sum_univ_two]
  · have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hd
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (P.det), mul_assoc, ← Matrix.det_mul, h2]
    simp [Matrix.det_fin_two]

theorem eigenvalues_pow_mul_self_eq_self (P : Matrix (Fin 2) (Fin 2) K) (hP : IsUnit P) (α β : K) (hα : α ≠ 0)
    (hβ : β ≠ 0) (Q : ℕ)
    (htr : Matrix.trace (P * Matrix.diagonal ![α, β] * P⁻¹) =
      Matrix.trace ((P * Matrix.diagonal ![α, β] * P⁻¹) ^ Q))
    (hdet : Matrix.det (P * Matrix.diagonal ![α, β] * P⁻¹) =
      Matrix.det ((P * Matrix.diagonal ![α, β] * P⁻¹) ^ Q)) :
    α ^ (Q * Q) = α ∧ β ^ (Q * Q) = β := by
  rw [matrix_two_conj_pow P _ hP, diagonal_two_pow] at htr hdet
  rw [(trace_det_conj_diagonal P hP α β).1, (trace_det_conj_diagonal P hP _ _).1] at htr
  rw [(trace_det_conj_diagonal P hP α β).2, (trace_det_conj_diagonal P hP _ _).2] at hdet
  have ka : (α ^ Q - α) * (α ^ Q - β) = 0 := by linear_combination (-α ^ Q) * htr + hdet
  have kb : (β ^ Q - β) * (β ^ Q - α) = 0 := by linear_combination (-β ^ Q) * htr + hdet
  rw [pow_mul, pow_mul]
  rcases mul_eq_zero.1 ka with h | h <;> rcases mul_eq_zero.1 kb with h' | h' <;>
    rw [sub_eq_zero] at h h'
  · rw [h, h, h', h']; exact ⟨rfl, rfl⟩
  · have hab : β = α := by
      have : α * β = α * α := by rw [hdet, h, h']
      exact mul_left_cancel₀ hα this
    subst hab; rw [h, h]; exact ⟨rfl, rfl⟩
  · have hab : α = β := by
      have : α * β = β * β := by rw [hdet, h, h']
      exact mul_right_cancel₀ hβ this
    subst hab; rw [h', h']; exact ⟨rfl, rfl⟩
  · exact ⟨by rw [h, h'], by rw [h', h]⟩

theorem pow_eq_one_of_conj_diagonal_pow_eq_one (P : Matrix (Fin 2) (Fin 2) K) (hP : IsUnit P) (α β : K) (e : ℕ)
    (h : (P * Matrix.diagonal ![α, β] * P⁻¹) ^ e = 1) : α ^ e = 1 ∧ β ^ e = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
  rw [matrix_two_conj_pow P _ hP, diagonal_two_pow] at h
  have h' : Matrix.diagonal ![α ^ e, β ^ e] = 1 := by
    have : P⁻¹ * (P * Matrix.diagonal ![α ^ e, β ^ e] * P⁻¹) * P = 1 := by
      rw [h, Matrix.mul_one, h1]
    rw [← this]; simp only [← Matrix.mul_assoc]; rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have e0 := congrFun (congrFun h' 0) 0
  have e1 := congrFun (congrFun h' 1) 1
  simp at e0 e1
  exact ⟨e0, e1⟩

theorem finite_conj_diagonal_rootsOfUnity (P : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (he : 0 < e) :
    {A : Matrix (Fin 2) (Fin 2) K | ∃ α β : K, α ^ e = 1 ∧ β ^ e = 1 ∧
      A = P * Matrix.diagonal ![α, β] * P⁻¹}.Finite := by
  classical
  let R : Set K := ((Polynomial.nthRoots e (1 : K)).toFinset : Set K)
  have hR : R.Finite := Finset.finite_toSet _
  refine ((hR.prod hR).image fun ab => P * Matrix.diagonal ![ab.1, ab.2] * P⁻¹).subset ?_
  rintro A ⟨α, β, ha, hb, rfl⟩
  refine ⟨(α, β), ⟨?_, ?_⟩, rfl⟩
  · simp [R, Polynomial.mem_nthRoots he, ha]
  · simp [R, Polynomial.mem_nthRoots he, hb]

end G
end PadicSections
