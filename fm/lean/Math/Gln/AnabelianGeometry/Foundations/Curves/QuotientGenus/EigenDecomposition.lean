import Mathlib

namespace PadicSections
namespace G

open Finset

variable {F : Type} [Field F]

def LagrangeResolventProjection (σ : F ≃+* F) (r : ℕ) (w : F) (j : ℕ) (z : F) : F :=
  ∑ i ∈ range r, w ^ (j * i) * σ^[i] z

theorem ringEquiv_iterate_apply_of_fixed (σ : F ≃+* F) (i : ℕ) (a : F) (ha : σ a = a) : σ^[i] a = a := by
  induction i with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, ha]

theorem lagrangeResolventProjection_eigen (σ : F ≃+* F) (r : ℕ) (w : F) (hw : w ^ r = 1) (hwσ : σ w = w)
    (hr : ∀ y, σ^[r] y = y) (j : ℕ) (z : F) :
    σ (LagrangeResolventProjection σ r w j z) * w ^ j = LagrangeResolventProjection σ r w j z := by
  unfold LagrangeResolventProjection
  rw [map_sum, Finset.sum_mul]
  have hT : ∀ i ∈ range r, σ (w ^ (j * i) * σ^[i] z) * w ^ j =
      w ^ (j * (i + 1)) * σ^[i + 1] z := by
    intro i _
    rw [map_mul, map_pow, hwσ, ← Function.iterate_succ_apply' (f := σ)]
    rw [mul_add, mul_one, pow_add]; ring
  rw [Finset.sum_congr rfl hT]
  have := Finset.sum_range_succ (fun i => w ^ (j * i) * σ^[i] z) r
  rw [Finset.sum_range_succ'] at this
  have hTr : w ^ (j * r) * σ^[r] z = w ^ (j * 0) * σ^[0] z := by
    rw [hr, mul_comm j r, pow_mul, hw, one_pow]; simp
  rw [hTr] at this
  exact add_right_cancel this

theorem geom_sum_pow_mul_eq_zero (r : ℕ) (w : F) (hw : w ^ r = 1) (i : ℕ) (hi : w ^ i ≠ 1) :
    ∑ j ∈ range r, w ^ (j * i) = 0 := by
  have h := geom_sum_mul (w ^ i) r
  rw [← pow_mul, mul_comm i r, pow_mul, hw, one_pow, sub_self] at h
  have h2 : ∑ j ∈ range r, (w ^ i) ^ j = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hi
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm]

theorem sum_lagrangeResolventProjection (σ : F ≃+* F) (r : ℕ) (w : F) (hw : w ^ r = 1)
    (hwi : ∀ i, 0 < i → i < r → w ^ i ≠ 1) (hr0 : 0 < r) (z : F) :
    ∑ j ∈ range r, LagrangeResolventProjection σ r w j z = (r : F) * z := by
  unfold LagrangeResolventProjection
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hr0)]
  · simp
  · intro i hi hi0
    rw [← Finset.sum_mul, geom_sum_pow_mul_eq_zero r w hw i
      (hwi i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.1 hi)), zero_mul]

end G
end PadicSections
