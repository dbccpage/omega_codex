import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.RationalResidues

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem placeOrder_one (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) : placeOrder₅ k V (1 : F) = 0 := by
  obtain ⟨t, htu⟩ := hu V
  have e := isDivOf_chosenPrincipalDivisor hd (one_ne_zero (α := F)) V t htu
  rw [map_one] at e
  rw [placeOrder_eq_chosenPrincipalDivisor]
  have e2 : V.1.valuation t ^ (0 : ℤ) = V.1.valuation t ^ (ChosenPrincipalDivisor (k := k) (1 : F) V) := by
    rw [zpow_zero]; exact e
  exact ((zpow_right_strictAnti₀ (valuation_uniformizer_pos₃ htu) htu.1).injective e2).symm

theorem placeOrder_zero (V : HPlace k F) : placeOrder₅ k V (0 : F) = 0 := by
  rw [placeOrder_eq_chosenPrincipalDivisor, chosenPrincipalDivisor_zero]; rfl

theorem valuation_lt_one_iff_placeOrder_pos (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {a : F} (ha : a ≠ 0) :
    V.1.valuation a < 1 ↔ 0 < placeOrder₅ k V a := by
  have h := valuation_le_iff_placeOrder_le hu hd V one_ne_zero ha
  rw [map_one, placeOrder_one hu hd V] at h
  rw [← not_le, h, not_le]

theorem placeOrder_nonneg_of_mem (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {a : F} (ha : a ∈ V.1) :
    0 ≤ placeOrder₅ k V a := by
  by_cases h0 : a = 0
  · rw [h0, placeOrder_zero]
  exact (valuation_le_one_iff_placeOrder_nonneg hu hd V h0).1 ((V.1.valuation_le_one_iff _).2 ha)

theorem placeOrder_neg_of_notMem (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {a : F} (ha : a ∉ V.1) :
    placeOrder₅ k V a < 0 := by
  have h0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have := (valuation_le_one_iff_placeOrder_nonneg hu hd V h0).not.1 (by rwa [V.1.valuation_le_one_iff])
  omega

theorem min_placeOrder_le_placeOrder_sub (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a - b ≠ 0) : min (placeOrder₅ k V a) (placeOrder₅ k V b) ≤ placeOrder₅ k V (a - b) := by
  have hm := V.1.valuation.map_sub a b
  rcases le_total (V.1.valuation a) (V.1.valuation b) with h | h
  · rw [max_eq_right h] at hm
    exact (min_le_right _ _).trans ((valuation_le_iff_placeOrder_le hu hd V hab hb).1 hm)
  · rw [max_eq_left h] at hm
    exact (min_le_left _ _).trans ((valuation_le_iff_placeOrder_le hu hd V hab ha).1 hm)

end

end Sa
end G
end PadicSections
