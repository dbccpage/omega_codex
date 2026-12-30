import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FiniteOrderGL2.DiagonalRootsOfUnity

namespace PadicSections
namespace G
open Matrix

variable {K : Type} [Field K]

theorem isUnit_coe_generalLinearGroup_fin_two (u : Matrix.GeneralLinearGroup (Fin 2) K) :
    IsUnit (u : Matrix (Fin 2) (Fin 2) K) := Units.isUnit u

theorem finite_centralizer_conj_eq_pow_mul [IsAlgClosed K] [CharZero K] (x : Matrix (Fin 2) (Fin 2) K)
    (hx : ∀ c : K, x ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) (n : ℕ) (hn : 0 < n) (hxn : x ^ n = 1)
    (N Q : ℕ) (hN : 0 < N) (hQ : 2 ≤ Q) :
    {u : Matrix.GeneralLinearGroup (Fin 2) K | (u : Matrix (Fin 2) (Fin 2) K) * x = x * u ∧
      ∃ z y : Matrix.GeneralLinearGroup (Fin 2) K, y * u = u * y ∧ y ^ N = 1 ∧
        z * u * z⁻¹ = u ^ Q * y}.Finite := by
  obtain ⟨P, hP, a, b, hab, hxP⟩ := exists_diagonalization_of_pow_eq_one x hx n hn hxn
  have he : 0 < N * (Q * Q - 1) := by
    apply Nat.mul_pos hN; have : 4 ≤ Q * Q := by nlinarith
    omega
  refine ((finite_conj_diagonal_rootsOfUnity P (N * (Q * Q - 1)) he).preimage
    (Set.injOn_of_injective Units.val_injective)).subset ?_
  rintro u ⟨hux, z, y, hyu, hyN, hz⟩
  set C := u ^ N with hC
  have hzC : z * C * z⁻¹ = C ^ Q := by
    rw [hC, ← conj_pow, hz, (Commute.pow_left (Commute.symm hyu) Q).mul_pow, hyN, mul_one,
      ← pow_mul, ← pow_mul, mul_comm]
  have hCx : (C : Matrix (Fin 2) (Fin 2) K) * x = x * C := by
    rw [hC, Units.val_pow_eq_pow_val]
    exact (Commute.pow_left hux N).eq
  obtain ⟨α, β, hαβ⟩ := exists_conj_diagonal_of_commute x P hP a b hab hxP _ hCx
  have hdetC : Matrix.det (C : Matrix (Fin 2) (Fin 2) K) = α * β := by
    rw [hαβ]; exact (trace_det_conj_diagonal P hP α β).2
  have hCu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_coe_generalLinearGroup_fin_two C)
  rw [hdetC] at hCu
  have hα : α ≠ 0 := left_ne_zero_of_mul hCu.ne_zero
  have hβ : β ≠ 0 := right_ne_zero_of_mul hCu.ne_zero
  have hzm : (z : Matrix (Fin 2) (Fin 2) K) * C * (z⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) =
      (C : Matrix (Fin 2) (Fin 2) K) ^ Q := by
    rw [← Units.val_pow_eq_pow_val, ← hzC]; rfl
  have hzinv : ((z⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (z : Matrix (Fin 2) (Fin 2) K)⁻¹ := by
    rw [Matrix.coe_units_inv]
  rw [hzinv] at hzm
  have htr : Matrix.trace (C : Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace ((C : Matrix (Fin 2) (Fin 2) K) ^ Q) := by
    rw [← hzm, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_coe_generalLinearGroup_fin_two z)), Matrix.one_mul]
  have hdt : Matrix.det (C : Matrix (Fin 2) (Fin 2) K) =
      Matrix.det ((C : Matrix (Fin 2) (Fin 2) K) ^ Q) := by
    rw [← hzm, Matrix.det_conj (isUnit_coe_generalLinearGroup_fin_two z)]
  rw [hαβ] at htr hdt
  obtain ⟨ha', hb'⟩ := eigenvalues_pow_mul_self_eq_self P hP α β hα hβ Q htr hdt
  have hq : Q * Q - 1 + 1 = Q * Q := by
    have : 4 ≤ Q * Q := by nlinarith
    omega
  have ha1 : α ^ (Q * Q - 1) = 1 := by
    apply mul_right_cancel₀ hα; rw [← pow_succ, hq, ha', one_mul]
  have hb1 : β ^ (Q * Q - 1) = 1 := by
    apply mul_right_cancel₀ hβ; rw [← pow_succ, hq, hb', one_mul]
  obtain ⟨α', β', hu'⟩ := exists_conj_diagonal_of_commute x P hP a b hab hxP _ hux
  have hue : (u : Matrix (Fin 2) (Fin 2) K) ^ (N * (Q * Q - 1)) = 1 := by
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← hC, hαβ, matrix_two_conj_pow P _ hP,
      diagonal_two_pow, ha1, hb1]
    have h11 : Matrix.diagonal ![(1 : K), 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [h11, Matrix.mul_one, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).1 hP)]
  rw [hu'] at hue
  obtain ⟨h1, h2⟩ := pow_eq_one_of_conj_diagonal_pow_eq_one P hP α' β' _ hue
  exact ⟨α', β', h1, h2, hu'⟩

end G
end PadicSections
