import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem finrank_eq_two_of_trace_pow_eq_power_sum {K L W : Type} [Field K] [CharZero K] [Field L] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (f : K →+* L) (A : Module.End K W) (hA : IsUnit A)
    (u v : L) (huv : u * v ≠ 0)
    (h : ∀ m : ℕ, 1 ≤ m → f (LinearMap.trace K W (A ^ m)) = u ^ m + v ^ m) :
    Module.finrank K W = 2 := by
  set s := LinearMap.trace K W A with hs
  set d := (s ^ 2 - LinearMap.trace K W (A ^ 2)) / 2 with hd
  have hf2 : f 2 ≠ 0 := by
    rw [_root_.map_ne_zero]; norm_num
  have hs' : f s = u + v := by simpa using h 1 le_rfl
  have hd' : f d = u * v := by
    have h2 := h 2 (by norm_num)
    have : f 2 * f d = f 2 * (u * v) := by
      rw [← map_mul, hd, mul_div_cancel₀ _ (two_ne_zero), map_sub, map_pow, hs', h2]
      rw [map_ofNat]; ring
    exact mul_left_cancel₀ hf2 this
  set N : Module.End K W := A ^ 2 - s • A + d • 1 with hN
  have hc : ∀ j : ℕ, 1 ≤ j → LinearMap.trace K W (A ^ j * N) = 0 := by
    intro j hj
    apply f.injective
    have e : A ^ j * N = A ^ (j + 2) - s • A ^ (j + 1) + d • A ^ j := by
      rw [hN, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_add, ← pow_succ]
    rw [e, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_add, map_sub,
      map_mul, map_mul, h _ (by omega), h _ (by omega), h _ hj, hs', hd', map_zero]
    ring
  have hnz : A.charpoly ≠ 0 := (LinearMap.charpoly_monic A).ne_zero
  obtain ⟨q, hq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    A.charpoly hnz 0
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0; apply hndvd; simpa [Polynomial.X_dvd_iff] using h0
  have hqA : aeval A q = 0 := by
    have h1 := LinearMap.aeval_self_charpoly A
    rw [hq, map_mul, map_pow] at h1
    have hu : IsUnit (aeval A (X - C (0 : K)) ^ rootMultiplicity 0 A.charpoly) := by
      simp only [map_zero, sub_zero, aeval_X, ]; exact hA.pow _
    exact (hu.mul_right_eq_zero).mp h1
  have htr : q.coeff 0 * LinearMap.trace K W N = 0 := by
    have e1 : LinearMap.trace K W (aeval A q * N) = 0 := by rw [hqA, zero_mul, map_zero]
    rw [aeval_eq_sum_range, Finset.sum_mul, map_sum, Finset.sum_range_succ'] at e1
    rw [Finset.sum_eq_zero] at e1
    · simpa [smul_mul_assoc] using e1
    · intro i _
      rw [smul_mul_assoc, map_smul, hc (i + 1) (by omega), smul_zero]
  have hN0 : LinearMap.trace K W N = 0 := (mul_eq_zero.mp htr).resolve_left hq0
  have hd0 : d ≠ 0 := by
    intro h0; apply huv; rw [← hd', h0, map_zero]
  have eN : LinearMap.trace K W N = d * ((Module.finrank K W : K) - 2) := by
    rw [hN, map_add, map_sub, map_smul, map_smul, LinearMap.trace_one, hd, smul_eq_mul,
      smul_eq_mul, ← hs]
    field_simp; ring
  rw [eN] at hN0
  have : (Module.finrank K W : K) = 2 := by
    have := (mul_eq_zero.mp hN0).resolve_left hd0
    linear_combination this
  exact_mod_cast this

theorem map_trace_sq_div_det_eq {K L : Type} [Field K] [CharZero K] [Field L] (f : K →+* L)
    (M : Matrix (Fin 2) (Fin 2) K) (u v : L)
    (h1 : f (Matrix.trace M) = u + v) (h2 : f (Matrix.trace (M * M)) = u ^ 2 + v ^ 2) :
    f (Matrix.trace M ^ 2 / Matrix.det M) = (u + v) ^ 2 / (u * v) := by
  have hf2 : f 2 ≠ 0 := by
    rw [_root_.map_ne_zero]; norm_num
  have hdet : f 2 * f (Matrix.det M) = f 2 * (u * v) := by
    have e : 2 * Matrix.det M = Matrix.trace M ^ 2 - Matrix.trace (M * M) := by
      rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [← map_mul, e, map_sub, map_pow, h1, h2, map_ofNat]; ring
  rw [map_div₀, map_pow, h1, mul_left_cancel₀ hf2 hdet]

end G
end PadicSections
