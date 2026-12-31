import Mathlib

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

variable {k : Type} [Field k]

def langRecursion (p : ℕ) (c : ℕ → k) (α : k) : ℕ → k
  | 0 => c 0 * α ^ p
  | (i + 1) => langRecursion p c α i ^ p + c (i + 1) * α ^ p

noncomputable def langRecursionPoly (p : ℕ) (c : ℕ → k) : ℕ → k[X]
  | 0 => C (c 0)
  | (i + 1) => X ^ (p ^ 2 - p) * langRecursionPoly p c i ^ p + C (c (i + 1))

theorem langRecursionPoly_eval (p : ℕ) (hp : 1 ≤ p) (c : ℕ → k) (α : k) (i : ℕ) :
    langRecursion p c α i = α ^ p * (langRecursionPoly p c i).eval α := by
  induction i with
  | zero => simp [langRecursion, langRecursionPoly]; ring
  | succ i ih =>
    simp only [langRecursion, langRecursionPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C, ih]
    have h2 : p ^ 2 - p + p = p * p := by
      have : p ≤ p ^ 2 := by nlinarith
      rw [Nat.sub_add_cancel this]; ring
    rw [mul_pow, ← pow_mul, mul_add, ← mul_assoc, ← pow_add, add_comm p (p ^ 2 - p), h2]; ring

theorem langRecursionPoly_ne (p : ℕ) (hp : 2 ≤ p) (c : ℕ → k) (i : ℕ) (h : ∃ j ≤ i, c j ≠ 0) :
    langRecursionPoly p c i ≠ 0 := by
  induction i with
  | zero =>
    obtain ⟨j, hj, hc⟩ := h
    have : j = 0 := by omega
    subst this; simpa [langRecursionPoly] using hc
  | succ i ih =>
    simp only [langRecursionPoly]
    by_cases hH : langRecursionPoly p c i = 0
    · rw [hH, zero_pow (by omega), mul_zero, zero_add]
      obtain ⟨j, hj, hc⟩ := h
      rcases Nat.lt_or_ge j (i + 1) with hji | hji
      · exact absurd hH (ih ⟨j, by omega, hc⟩)
      · have : j = i + 1 := by omega
        subst this; simpa using hc
    · have hd : 0 < (X ^ (p ^ 2 - p) * langRecursionPoly p c i ^ p : k[X]).natDegree := by
        rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hH), natDegree_X_pow]
        have : p < p ^ 2 := by nlinarith
        omega
      intro h0
      have := congrArg natDegree h0
      rw [natDegree_add_C, natDegree_zero] at this
      omega

theorem exists_ne_zero_langRecursion_eq_self [IsAlgClosed k] (p : ℕ) (hp : 2 ≤ p) (c : ℕ → k) (i : ℕ) (h : ∃ j ≤ i, c j ≠ 0) :
    ∃ α : k, α ≠ 0 ∧ langRecursion p c α i = α := by
  set H := langRecursionPoly p c i
  have hH : H ≠ 0 := langRecursionPoly_ne p hp c i h
  set Q : k[X] := X ^ (p - 1) * H - C 1
  have hdQ : Q.natDegree ≠ 0 := by
    simp only [Q]
    rw [natDegree_sub_C, natDegree_mul (pow_ne_zero _ X_ne_zero) hH, natDegree_X_pow]
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q (by
    intro h0; apply hdQ; exact natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
  have hQ : α ^ (p - 1) * H.eval α = 1 := by
    have := hα; simp only [Q, IsRoot, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  refine ⟨α, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow (by omega), zero_mul] at hQ
    exact zero_ne_one hQ
  · rw [langRecursionPoly_eval p (by omega) c α i]
    have : p = (p - 1) + 1 := by omega
    rw [this, pow_succ, mul_comm (α ^ (p - 1)) α, mul_assoc, ← this, hQ, mul_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
