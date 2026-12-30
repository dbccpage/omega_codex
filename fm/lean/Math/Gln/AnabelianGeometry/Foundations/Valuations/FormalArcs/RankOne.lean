import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.RankOneValuationNorm

variable {E : Type} [Field E] (A : ValuationSubring E) (N : E → ℝ)
  (hN : ∀ x, x ∈ A ↔ N x ≤ 1) (hmul : ∀ x y, N (x * y) = N x * N y)
  (hpos : ∀ x, x ≠ 0 → 0 < N x) (hzero : N 0 = 0)

include hmul hpos in
theorem N_one : N 1 = 1 := by
  have h := hmul 1 1
  rw [one_mul] at h
  have hp := hpos 1 one_ne_zero
  nlinarith [h]

include hmul hpos in
theorem N_inv (x : E) (hx : x ≠ 0) : N x⁻¹ = (N x)⁻¹ := by
  have h := hmul x x⁻¹
  rw [mul_inv_cancel₀ hx, N_one N hmul hpos] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

include hN hmul hpos in
include hzero in
theorem val_lt_one_iff (z : E) (hz : z ∈ A) : A.valuation z < 1 ↔ N z < 1 := by
  by_cases h0 : z = 0
  · subst h0; simp [hzero]
  · have hv : A.valuation z ≠ 0 := by simpa using h0
    rw [← not_le, ← not_le]
    constructor
    · intro h hN1
      apply h
      have hle : N z⁻¹ ≤ 1 := by
        rw [N_inv N hmul hpos z h0]
        have := (hN z).1 hz
        have hzeq : N z = 1 := le_antisymm this hN1
        rw [hzeq, inv_one]
      have hin : z⁻¹ ∈ A := (hN _).2 hle
      have := (A.valuation_le_one_iff z⁻¹).2 hin
      rw [map_inv₀] at this
      exact (inv_le_one₀ (zero_lt_iff.2 hv)).1 this
    · intro h hv1
      apply h
      have hvz : A.valuation z = 1 := le_antisymm ((A.valuation_le_one_iff z).2 hz) hv1
      have hin : z⁻¹ ∈ A := by
        rw [← A.valuation_le_one_iff, map_inv₀, hvz, inv_one]
      have := (hN _).1 hin
      rw [N_inv N hmul hpos z h0] at this
      exact (inv_le_one₀ (hpos z h0)).1 this

include hmul hpos in
theorem N_pow (x : E) (n : ℕ) : N (x ^ n) = N x ^ n := by
  induction n with
  | zero => simp [N_one N hmul hpos]
  | succ n ih => rw [pow_succ, hmul, ih, pow_succ]

include hN hmul hpos hzero in
theorem rank_one : ∀ x : A, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal A,
    ∃ n : ℕ, y ^ n ∈ Ideal.span {x} := by
  intro x hx y hy
  have hy1 : N y < 1 :=
    (val_lt_one_iff A N hN hmul hpos hzero y y.2).1 ((A.valuation_lt_one_iff y).1 hy)
  have hx0 : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
  have hxp := hpos x hx0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hxp hy1
  have hw : (y : E) ^ n * (x : E)⁻¹ ∈ A := by
    rw [hN, hmul, N_pow N hmul hpos, N_inv N hmul hpos _ hx0]
    rw [← div_eq_mul_inv, div_le_one hxp]
    exact hn.le
  refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨_, hw⟩, Subtype.ext ?_⟩⟩
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  field_simp

end PadicSections.G.FunctionFieldLanglands.RankOneValuationNorm
