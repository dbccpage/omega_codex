import Mathlib

namespace PadicSections
namespace G

def isDVRWithUniformizer {L : Type} [Field L] (A : ValuationSubring L) (τ : L) : Prop :=
  IsDiscreteValuationRing A ∧ A.valuation τ < 1 ∧
    ∀ a : L, A.valuation a < 1 → A.valuation a ≤ A.valuation τ

variable {L : Type} [Field L]

theorem uniformizer_ne_zero_of_isDVRWithUniformizer {A : ValuationSubring L} {τ : L}
    (hA : isDVRWithUniformizer A τ) : τ ≠ 0 := by
  intro h0
  have := hA.1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hm : ϖ ∈ IsLocalRing.maximalIdeal A := hϖ.not_isUnit
  have h1 := (A.valuation_lt_one_iff ϖ).1 hm
  have h2 := hA.2.2 _ h1
  rw [h0, map_zero] at h2
  have h3 : A.valuation (ϖ : L) = 0 := le_antisymm h2 zero_le
  rw [Valuation.zero_iff] at h3
  exact hϖ.ne_zero (Subtype.ext h3)

theorem exists_valuation_uniformizer_pow_mul_lt_one {A : ValuationSubring L} {τ : L}
    (hA : isDVRWithUniformizer A τ) (b : L) : ∃ R : ℕ, A.valuation (τ ^ R * b) < 1 := by
  have := hA.1
  by_contra hc
  push Not at hc
  have hb : b ≠ 0 := by
    intro hb; have := hc 0; rw [hb, mul_zero, map_zero] at this; exact absurd this (by simp)
  have hτA : τ ∈ A := A.mem_of_valuation_le_one _ hA.2.1.le
  have hx : b⁻¹ ∈ A := A.mem_of_valuation_le_one _ (by
    rw [Valuation.map_inv]; exact inv_le_one_of_one_le₀ (by simpa using hc 0))
  have hin : (⟨b⁻¹, hx⟩ : A) ∈ ⨅ R : ℕ, (IsLocalRing.maximalIdeal A) ^ R := by
    rw [Submodule.mem_iInf]
    intro R
    have hy : (τ ^ R * b)⁻¹ ∈ A := A.mem_of_valuation_le_one _ (by
      rw [Valuation.map_inv]; exact inv_le_one_of_one_le₀ (hc R))
    have heq : (⟨b⁻¹, hx⟩ : A) = (⟨τ, hτA⟩ : A) ^ R * ⟨_, hy⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      have := uniformizer_ne_zero_of_isDVRWithUniformizer hA
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ this), one_mul]
    rw [heq]
    apply Ideal.mul_mem_right
    apply Ideal.pow_mem_pow
    exact (A.valuation_lt_one_iff _).2 hA.2.1
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsMaximal.ne_top inferInstance)] at hin
  rw [Ideal.mem_bot] at hin
  have := congrArg Subtype.val hin
  simp at this
  exact hb this

theorem eventually_valuation_pow_mul_lt_one₃ {A : ValuationSubring L} {τ : L}
    (hA : isDVRWithUniformizer A τ) (a b : L) (ha : A.valuation a < 1) :
    ∃ R : ℕ, ∀ r ≥ R, A.valuation (a ^ r * b) < 1 := by
  obtain ⟨R, hR⟩ := exists_valuation_uniformizer_pow_mul_lt_one hA b
  refine ⟨R, fun r hr => ?_⟩
  have hat := hA.2.2 a ha
  calc A.valuation (a ^ r * b) = A.valuation a ^ r * A.valuation b := by rw [map_mul, map_pow]
    _ ≤ A.valuation τ ^ R * A.valuation b := by
        apply mul_le_mul_left
        calc A.valuation a ^ r ≤ A.valuation τ ^ r := pow_le_pow_left₀ zero_le hat r
          _ ≤ A.valuation τ ^ R := pow_le_pow_of_le_one zero_le hA.2.1.le hr
    _ = A.valuation (τ ^ R * b) := by rw [map_mul, map_pow]
    _ < 1 := hR

theorem eq_of_le_of_isDVRWithUniformizer {A B : ValuationSubring L} {τ : L}
    (hA : isDVRWithUniformizer A τ) (hB : isDVRWithUniformizer B τ) (hle : A ≤ B) :
    A = B := by
  by_contra hne
  have : ¬ B ≤ A := fun h => hne (le_antisymm hle h)
  obtain ⟨x, hxB, hxA⟩ := Set.not_subset.1 this
  have hx0 : x ≠ 0 := by rintro rfl; exact hxA A.zero_mem
  have h1 : 1 < A.valuation x := by
    rw [← not_le, A.valuation_le_one_iff]; exact hxA
  have h2 : A.valuation x⁻¹ < 1 := (Valuation.one_lt_val_iff _ hx0).1 h1
  have h3 := hA.2.2 _ h2
  have hτ := uniformizer_ne_zero_of_isDVRWithUniformizer hA
  have h4 : x⁻¹ / τ ∈ A := A.mem_of_valuation_le_one _ (by
    rw [Valuation.map_div]
    rcases eq_or_ne (A.valuation τ) 0 with h | h
    · rw [Valuation.zero_iff] at h; exact absurd h hτ
    · exact div_le_one_of_le₀ h3 zero_le)
  have h5 : B.valuation (x⁻¹ / τ) ≤ 1 := B.valuation_le_one ⟨_, hle h4⟩
  have h6 : B.valuation x⁻¹ < 1 := by
    have : x⁻¹ = τ * (x⁻¹ / τ) := by field_simp
    rw [this, map_mul]
    calc B.valuation τ * B.valuation (x⁻¹ / τ) ≤ B.valuation τ * 1 := mul_le_mul_right h5 _
      _ < 1 := by rw [mul_one]; exact hB.2.1
  have h7 : B.valuation x ≤ 1 := (B.valuation_le_one_iff x).2 hxB
  have : B.valuation (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc B.valuation x * B.valuation x⁻¹ ≤ 1 * B.valuation x⁻¹ := mul_le_mul_left h7 _
      _ < 1 := by rw [one_mul]; exact h6
  rw [mul_inv_cancel₀ hx0, map_one] at this
  exact lt_irrefl _ this

end G
end PadicSections
