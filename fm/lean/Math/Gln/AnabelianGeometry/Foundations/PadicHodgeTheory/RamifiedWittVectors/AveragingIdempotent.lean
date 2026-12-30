import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.IdempotentQuotientTorsionFree

section S
variable {T : Type} [CommRing T] (w : T) (n : ℕ) (u : T) (hu : u * n = 1) (hw : w ^ n = 1)

def ei : T := u * ∑ j ∈ Finset.range n, w ^ j

include hw in
theorem mul_averaging_idempotent : w * ei w n u = ei w n u := by
  unfold ei
  have : w * ∑ j ∈ Finset.range n, w ^ j = ∑ j ∈ Finset.range n, w ^ j := by
    have h := geom_sum_mul w n
    rw [hw, sub_self] at h
    linear_combination h
  calc w * (u * ∑ j ∈ Finset.range n, w ^ j) = u * (w * ∑ j ∈ Finset.range n, w ^ j) := by ring
    _ = _ := by rw [this]

include hw in
theorem pow_mul_averagingIdempotent (j : ℕ) : w ^ j * ei w n u = ei w n u := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, mul_averaging_idempotent w n u hw, ih]

include hu hw in
theorem averagingIdempotent_mul_self : ei w n u * ei w n u = ei w n u := by
  have h : (∑ j ∈ Finset.range n, w ^ j) * ei w n u = n * ei w n u := by
    rw [Finset.sum_mul]
    simp only [pow_mul_averagingIdempotent w n u hw, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ei w n u * ei w n u = u * ((∑ j ∈ Finset.range n, w ^ j) * ei w n u) := by unfold ei; ring
    _ = u * (n * ei w n u) := by rw [h]
    _ = ei w n u := by rw [← mul_assoc, hu, one_mul]

include hu hw in
theorem mem_iff (x : T) : x ∈ Ideal.span {1 - ei w n u} ↔ ei w n u * x = 0 := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    have := averagingIdempotent_mul_self w n u hu hw
    linear_combination (-a) * this
  · intro h; exact ⟨x, by linear_combination -h⟩

include hu hw in
theorem w_one : Ideal.Quotient.mk (Ideal.span {1 - ei w n u}) w = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {1 - ei w n u})), Ideal.Quotient.eq, mem_iff w n u hu hw]
  have := mul_averaging_idempotent w n u hw
  linear_combination this

variable (p : T)

include hu hw in
theorem quotient_idempotent_eq_zero_of_p_mul (hnz : ∀ a : T, p * a = 0 → a = 0) (x : T)
    (h : Ideal.Quotient.mk (Ideal.span {1 - ei w n u}) p * Ideal.Quotient.mk _ x = 0) :
    Ideal.Quotient.mk (Ideal.span {1 - ei w n u}) x = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_iff w n u hu hw] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_iff w n u hu hw]
  exact hnz _ (by linear_combination h)

include hu hw in
theorem quotient_mk_eq_zero_of_forall_pow_mul (hsep : ∀ y : T, (∀ m : ℕ, ∃ b, y = p ^ m * b) → y = 0) (y : T)
    (h : ∀ m : ℕ, ∃ b : T, Ideal.Quotient.mk (Ideal.span {1 - ei w n u}) y =
      Ideal.Quotient.mk _ p ^ m * Ideal.Quotient.mk _ b) :
    Ideal.Quotient.mk (Ideal.span {1 - ei w n u}) y = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_iff w n u hu hw]
  apply hsep
  intro m
  obtain ⟨b, hb⟩ := h m
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq, mem_iff w n u hu hw] at hb
  exact ⟨ei w n u * b, by linear_combination hb⟩
end S
end PadicSections.G.IdempotentQuotientTorsionFree
