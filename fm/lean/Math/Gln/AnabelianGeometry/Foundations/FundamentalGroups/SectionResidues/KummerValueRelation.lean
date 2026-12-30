import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem CRdSixC2SecResVal_keep_lt {M : Type} [Field M] (W : ValuationSubring M) (τ : M ≃+* M)
    (hτ : ∀ m, τ m ∈ W ↔ m ∈ W) (x : M) (hx : W.valuation x < 1) : W.valuation (τ x) < 1 := by
  have hxO : x ∈ W := (W.valuation_le_one_iff x).1 hx.le
  have htO : τ x ∈ W := (hτ x).2 hxO
  by_contra hc1
  push Not at hc1
  have heq : W.valuation (τ x) = 1 := le_antisymm ((W.valuation_le_one_iff _).2 htO) hc1
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at heq; exact zero_ne_one heq
  have hinv : τ x⁻¹ ∈ W := by
    rw [map_inv₀]
    exact (W.valuation_le_one_iff _).1 (by rw [map_inv₀, heq, inv_one])
  have := (W.valuation_le_one_iff _).2 ((hτ _).1 hinv)
  rw [map_inv₀] at this
  have hpos : 0 < W.valuation x := by
    rw [zero_lt_iff, Ne, map_eq_zero]; exact hx0
  exact absurd hx (not_lt.2 ((inv_le_one₀ hpos).1 this))

theorem CRdSixC2SecResVal_const_eq {A M : Type} [Field A] [Field M] (ι : A →+* M)
    (W : ValuationSubring M) (hι : ∀ a, ι a ∈ W) (a b : A)
    (h : W.valuation (ι a - ι b) < 1) : a = b := by
  by_contra hne
  have h0 : a - b ≠ 0 := sub_ne_zero.2 hne
  have h1 : ι (a - b)⁻¹ ∈ W := hι _
  rw [map_inv₀, map_sub] at h1
  have h2 := (W.valuation_le_one_iff _).2 h1
  rw [map_inv₀] at h2
  have hpos : 0 < W.valuation (ι a - ι b) := by
    rw [zero_lt_iff, Ne, map_eq_zero, ← map_sub]
    exact (map_ne_zero ι).2 h0
  exact absurd h (not_lt.2 ((inv_le_one₀ hpos).1 h2))

theorem CRdSixC2SecResVal_comb {A M : Type} [Field A] [Field M] (ι : A →+* M)
    (W : ValuationSubring M) (hι : ∀ a, ι a ∈ W) (ta : A ≃+* A) (τ : M ≃+* M)
    (hτ : ∀ m, τ m ∈ W ↔ m ∈ W) (hτa : ∀ a, τ (ι a) = ι (ta a))
    (ζ v ω : A) (y w : M) (hy : τ y = ι ζ * w * y)
    (hv : W.valuation (y - ι v) < 1) (hw : W.valuation (w - ι ω) < 1) :
    ta v = ζ * ω * v := by
  apply CRdSixC2SecResVal_const_eq ι W hι
  have h1 : W.valuation (τ (y - ι v)) < 1 := CRdSixC2SecResVal_keep_lt W τ hτ _ hv
  rw [map_sub, hτa, hy] at h1
  have hwO : w ∈ W := by
    have : w = (w - ι ω) + ι ω := by ring
    rw [this]; exact W.add_mem _ _ ((W.valuation_le_one_iff _).1 hw.le) (hι ω)
  have h2 : W.valuation (ι ζ * w * y - ι (ζ * ω * v)) < 1 := by
    have : ι ζ * w * y - ι (ζ * ω * v) = ι ζ * (w * (y - ι v) + ι v * (w - ι ω)) := by
      simp only [map_mul]; ring
    rw [this, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hι ζ))) ?_
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 hwO)) hv
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hι v))) hw
  have h3 : ι (ta v) - ι (ζ * ω * v) = (ι (ta v) - ι ζ * w * y) + (ι ζ * w * y - ι (ζ * ω * v)) := by
    ring
  rw [h3]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h2)
  rw [← Valuation.map_neg, neg_sub]
  exact h1

end G
end PadicSections

end
