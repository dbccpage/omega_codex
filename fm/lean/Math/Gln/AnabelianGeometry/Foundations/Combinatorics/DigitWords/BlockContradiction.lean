import Mathlib

namespace PadicSections
namespace G
namespace Hzk

theorem carry_sub_eq_pow_mul_of_const_block (q α : ℤ) (e a : ℕ → ℤ) (p : ℕ) : ∀ M : ℕ,
    (∀ j < M, a (p + j) = α) → (∀ j < M, q * e (p + j + 1) = e (p + j) + a (p + j)) →
    (q - 1) * e p - α = q ^ M * ((q - 1) * e (p + M) - α) := by
  intro M
  induction M with
  | zero => intro _ _; simp
  | succ M ih =>
    intro ha hr
    have h1 := ih (fun j hj => ha j (by omega)) (fun j hj => hr j (by omega))
    have h2 := hr M (by omega)
    have h3 := ha M (by omega)
    rw [h3] at h2
    have h4 : p + (M + 1) = p + M + 1 := by omega
    rw [h4, h1, pow_succ]
    linear_combination (-(q ^ M * (q - 1))) * h2

theorem carry_sub_eq_zero_of_const_block_of_abs_lt (q α : ℤ) (e a : ℕ → ℤ) (p M : ℕ) (hq : 0 < q)
    (ha : ∀ j < M, a (p + j) = α) (hr : ∀ j < M, q * e (p + j + 1) = e (p + j) + a (p + j))
    (hb : |(q - 1) * e p - α| < q ^ M) :
    (q - 1) * e (p + M) - α = 0 := by
  have h := carry_sub_eq_pow_mul_of_const_block q α e a p M ha hr
  rw [h, abs_mul, abs_of_pos (pow_pos hq M)] at hb
  have hp : 0 < q ^ M := pow_pos hq M
  have : |(q - 1) * e (p + M) - α| < 1 := by nlinarith
  exact Int.abs_lt_one_iff.mp this

theorem false_of_carryRecurrence_block (q α β B : ℤ) (e a : ℕ → ℤ) (n p M : ℕ) (hq : 2 ≤ q) (hab : α ≠ β)
    (he : ∀ k, k ≤ n → |e k| ≤ B) (hr : ∀ k, k < n → q * e (k + 1) = e k + a k)
    (hM : (q - 1) * B + |α| < q ^ M) (hn : p + 2 * M + 1 ≤ n)
    (h1 : ∀ j < M, a (p + j) = α) (h2 : a (p + M) = β)
    (h3 : ∀ j < M, a (p + M + 1 + j) = α) : False := by
  have hq0 : 0 < q := by omega
  have hbd : ∀ k, k ≤ n → |(q - 1) * e k - α| < q ^ M := by
    intro k hk
    have := he k hk
    calc |(q - 1) * e k - α| ≤ |(q - 1) * e k| + |α| := abs_sub _ _
      _ = (q - 1) * |e k| + |α| := by rw [abs_mul, abs_of_pos (by omega : (0:ℤ) < q - 1)]
      _ ≤ (q - 1) * B + |α| := by nlinarith
      _ < q ^ M := hM
  have z1 := carry_sub_eq_zero_of_const_block_of_abs_lt q α e a p M hq0 h1 (fun j hj => hr _ (by omega)) (hbd p (by omega))
  have z2' := carry_sub_eq_zero_of_const_block_of_abs_lt q α e a (p + M + 1) M hq0 h3 (fun j hj => hr _ (by omega))
    (hbd _ (by omega))
  have z2 : (q - 1) * e (p + M + 1) - α = 0 := by
    have h := carry_sub_eq_pow_mul_of_const_block q α e a (p + M + 1) M h3 (fun j hj => hr _ (by omega))
    rw [h, z2', mul_zero]
  have st := hr (p + M) (by omega)
  rw [h2] at st
  have : (q - 1) * (β - α) = 0 := by linear_combination (-(q - 1)) * st - z1 + q * z2
  rcases mul_eq_zero.mp this with h | h
  · omega
  · exact hab (by linarith)

end Hzk
end G
end PadicSections
