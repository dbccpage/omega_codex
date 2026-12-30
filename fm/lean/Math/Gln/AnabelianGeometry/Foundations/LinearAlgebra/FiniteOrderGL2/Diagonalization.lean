import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FiniteOrderGL2.Scalar

namespace PadicSections
namespace G
open Matrix

variable {K : Type} [Field K]

theorem exists_eigenvector_of_trace_det (x : Matrix (Fin 2) (Fin 2) K) (a b : K)
    (htr : x 0 0 + x 1 1 = a + b) (hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 = a * b) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ x *ᵥ v = a • v := by
  have hd : (x - a • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.one_apply]
    linear_combination hdet - a * htr
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine ⟨v, hv0, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  exact hv

theorem coeff_eq_zero_of_eigenvectors_of_ne (x : Matrix (Fin 2) (Fin 2) K) (a b : K) (hab : a ≠ b)
    (v w : Fin 2 → K) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : x *ᵥ v = a • v) (hw : x *ᵥ w = b • w)
    (u0 u1 : K) (h : u0 • v + u1 • w = 0) : u0 = 0 ∧ u1 = 0 := by
  have h1 : x *ᵥ (u0 • v + u1 • w) = 0 := by rw [h, Matrix.mulVec_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv, hw] at h1
  have h2 : ((b - a) * u1) • w = 0 := by
    have : a • (u0 • v + u1 • w) = 0 := by rw [h, smul_zero]
    calc ((b - a) * u1) • w = (u0 • a • v + u1 • b • w) - a • (u0 • v + u1 • w) := by module
      _ = 0 := by rw [h1, this, sub_zero]
  have hu1 : u1 = 0 := by
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hab))
    · exact absurd h3 hw0
  subst hu1
  rw [zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right hv0, rfl⟩

theorem exists_diagonalization_of_pow_eq_one [IsAlgClosed K] [CharZero K] (x : Matrix (Fin 2) (Fin 2) K)
    (hx : ∀ c : K, x ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) (n : ℕ) (hn : 0 < n) (hxn : x ^ n = 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, IsUnit P ∧ ∃ a b : K, a ≠ b ∧
      x * P = P * Matrix.diagonal ![a, b] := by
  obtain ⟨a, b, htr, hdet⟩ := exists_add_eq_and_mul_eq_of_isAlgClosed (x 0 0 + x 1 1) (x 0 0 * x 1 1 - x 0 1 * x 1 0)
  have hab : a ≠ b := by
    rintro rfl
    exact hx a (eq_smul_one_of_pow_eq_one_of_double_eigenvalue x a htr.symm hdet.symm n hn hxn)
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_trace_det x a b htr.symm hdet.symm
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector_of_trace_det x b a (by linear_combination -htr) (by linear_combination -hdet)
  let P : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => ![v, w] j i
  have hPu : ∀ u : Fin 2 → K, P *ᵥ u = u 0 • v + u 1 • w := by
    intro u; ext i
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  refine ⟨P, ?_, a, b, hab, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hd
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    rw [hPu] at hu
    obtain ⟨h0, h1⟩ := coeff_eq_zero_of_eigenvectors_of_ne x a b hab v w hv0 hw0 hv hw _ _ hu
    apply hu0; ext i; fin_cases i <;> simp [h0, h1]
  · have ev : ∀ i, (x *ᵥ v) i = a * v i := fun i => by rw [hv]; rfl
    have ew : ∀ i, (x *ᵥ w) i = b * w i := fun i => by rw [hw]; rfl
    ext i j
    fin_cases j
    · have := ev i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      linear_combination this
    · have := ew i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      linear_combination this

end G
end PadicSections
