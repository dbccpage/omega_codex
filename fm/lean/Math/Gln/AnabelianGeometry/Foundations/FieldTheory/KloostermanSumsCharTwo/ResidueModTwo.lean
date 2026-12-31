import Mathlib

namespace PadicSections
namespace G

variable (PP : ValuationSubring (AlgebraicClosure ℚ))

def IsPow64FixedModTwo (y : PP) : Prop :=
  Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : PP)}) y ^ 64 =
    Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : PP)}) y

theorem isPow64FixedModTwo_of_pow_eq (y : PP) (h : y ^ 64 = y) : IsPow64FixedModTwo PP y := by
  unfold IsPow64FixedModTwo; rw [← map_pow, h]

theorem isPow64FixedModTwo_mul (y z : PP) (hy : IsPow64FixedModTwo PP y) (hz : IsPow64FixedModTwo PP z) :
    IsPow64FixedModTwo PP (y * z) := by
  unfold IsPow64FixedModTwo at *; rw [map_mul, mul_pow, hy, hz]

theorem isPow64FixedModTwo_add (h2 : ((2 : ℕ) : PP) ∈ nonunits PP) (y z : PP) (hy : IsPow64FixedModTwo PP y)
    (hz : IsPow64FixedModTwo PP z) : IsPow64FixedModTwo PP (y + z) := by
  have : CharP (PP ⧸ Ideal.span {((2 : ℕ) : PP)}) 2 := CharP.quotient PP 2 h2
  unfold IsPow64FixedModTwo at *
  rw [map_add, show (64 : ℕ) = 2 ^ 6 by norm_num, add_pow_char_pow]
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num] at hy hz
  rw [hy, hz]

theorem isPow64FixedModTwo_zero : IsPow64FixedModTwo PP 0 := isPow64FixedModTwo_of_pow_eq PP 0 (by simp)

theorem isPow64FixedModTwo_sum (h2 : ((2 : ℕ) : PP) ∈ nonunits PP) {ι : Type*} (s : Finset ι) (f : ι → PP)
    (hf : ∀ i ∈ s, IsPow64FixedModTwo PP (f i)) : IsPow64FixedModTwo PP (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPow64FixedModTwo_zero PP
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPow64FixedModTwo_add PP h2 _ _ (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem exists_eq_two_mul_of_mul_eq_two_mul_of_residue_ne_zero (y z c : PP) (h : y * z = 2 * c)
    (hz : IsLocalRing.residue PP z ≠ 0) : ∃ d : PP, y = 2 * d := by
  have hu : IsUnit z := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]; exact hz
  obtain ⟨u, rfl⟩ := hu
  refine ⟨c * ↑u⁻¹, ?_⟩
  calc y = y * ↑u * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 2 * (c * ↑u⁻¹) := by rw [h]; ring

theorem residue_neg_one_ne_zero : (IsLocalRing.residue PP (-1 : PP)) ≠ 0 := by simp

theorem exists_eq_two_mul_of_isPow64FixedModTwo (y : PP) (hy : IsPow64FixedModTwo PP y) (h0 : IsLocalRing.residue PP y = 0) :
    ∃ d : PP, y = 2 * d := by
  unfold IsPow64FixedModTwo at hy
  have hm : y ^ 64 - y ∈ Ideal.span {((2 : ℕ) : PP)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hy, sub_self]
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hm
  apply exists_eq_two_mul_of_mul_eq_two_mul_of_residue_ne_zero PP y (y ^ 63 - 1) k (by push_cast at hk; linear_combination -hk)
  rw [map_sub, map_pow, h0, map_one]; simp

theorem exists_natCast_eq_add_two_mul_add_four_mul (T c : PP) (hT : T ^ 2 = T + 2 * c) (e : ℕ) (he : e = 0 ∨ e = 1)
    (hr : IsLocalRing.residue PP T = (e : IsLocalRing.ResidueField PP)) :
    ∃ E : PP, (e : PP) = T + 2 * c + 4 * E := by
  obtain ⟨d, hd⟩ : ∃ d : PP, T = e + 2 * d := by
    rcases he with rfl | rfl
    · obtain ⟨d, hd⟩ := exists_eq_two_mul_of_mul_eq_two_mul_of_residue_ne_zero PP T (T - 1) c (by linear_combination hT)
        (by rw [map_sub, hr]; simp)
      exact ⟨d, by simpa using hd⟩
    · obtain ⟨d, hd⟩ := exists_eq_two_mul_of_mul_eq_two_mul_of_residue_ne_zero PP (T - 1) T c (by linear_combination hT)
        (by rw [hr]; simp)
      exact ⟨d, by push_cast; linear_combination hd⟩
  have hee : ((e : PP)) ^ 2 = e := by rcases he with rfl | rfl <;> simp
  have h2d : (2 : PP) * (d - 2 * e * d - 2 * d ^ 2 + c) = 0 := by
    rw [hd] at hT; linear_combination -hT + hee
  have hd' : d = 2 * e * d + 2 * d ^ 2 - c := by
    have := (mul_eq_zero.mp h2d).resolve_left two_ne_zero
    linear_combination this
  exact ⟨-(e * d + d ^ 2), by linear_combination -hd - 2 * hd'⟩

end G
end PadicSections
