import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Defs

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def ChosenPrincipalDivisor (f : F) : HDiv k F := if h : f ≠ 0 ∧ ∃ D, IsDivOf k F f D then h.2.choose else 0

theorem placeOrder_eq_chosenPrincipalDivisor (V : HPlace k F) (f : F) : placeOrder₅ k V f = (ChosenPrincipalDivisor (k := k) f) V := by
  unfold placeOrder₅ ChosenPrincipalDivisor; split_ifs <;> simp

theorem chosenPrincipalDivisor_zero : ChosenPrincipalDivisor (k := k) (0 : F) = 0 := by
  unfold ChosenPrincipalDivisor; simp

theorem isDivOf_chosenPrincipalDivisor (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) {f : F} (hf : f ≠ 0) :
    IsDivOf k F f (ChosenPrincipalDivisor (k := k) f) := by
  have h : f ≠ 0 ∧ ∃ D, IsDivOf k F f D := ⟨hf, hd f hf⟩
  unfold ChosenPrincipalDivisor; rw [dif_pos h]; exact h.2.choose_spec

theorem valuation_uniformizer_pos₃ {V : HPlace k F} {t : F} (htu : IsUnif V t) : 0 < V.1.valuation t :=
  lt_of_le_of_ne zero_le (Ne.symm (Voc_unif_ne_zero V htu))

theorem valuation_le_iff_placeOrder_le (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : V.1.valuation a ≤ V.1.valuation b ↔ placeOrder₅ k V b ≤ placeOrder₅ k V a := by
  obtain ⟨t, htu⟩ := hu V
  rw [placeOrder_eq_chosenPrincipalDivisor, placeOrder_eq_chosenPrincipalDivisor, isDivOf_chosenPrincipalDivisor hd ha V t htu, isDivOf_chosenPrincipalDivisor hd hb V t htu]
  exact zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos₃ htu) htu.1

theorem valuation_le_one_iff_placeOrder_nonneg (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {a : F} (ha : a ≠ 0) :
    V.1.valuation a ≤ 1 ↔ 0 ≤ placeOrder₅ k V a := by
  have h := valuation_le_iff_placeOrder_le hu hd V ha one_ne_zero
  rw [map_one] at h
  rw [h]
  have h1 : placeOrder₅ k V (1 : F) = 0 := by
    obtain ⟨t, htu⟩ := hu V
    have e := isDivOf_chosenPrincipalDivisor hd (one_ne_zero (α := F)) V t htu
    rw [map_one] at e
    rw [placeOrder_eq_chosenPrincipalDivisor]
    have e2 : V.1.valuation t ^ (0 : ℤ) = V.1.valuation t ^ (ChosenPrincipalDivisor (k := k) (1 : F) V) := by
      rw [zpow_zero]; exact e
    exact ((zpow_right_strictAnti₀ (valuation_uniformizer_pos₃ htu) htu.1).injective e2).symm
  rw [h1]

theorem placeOrder_neg (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) (a : F) :
    placeOrder₅ k V (-a) = placeOrder₅ k V a := by
  by_cases ha : a = 0
  · simp [ha]
  have ha' : -a ≠ 0 := neg_ne_zero.2 ha
  have h1 := (valuation_le_iff_placeOrder_le hu hd V ha ha').1 (by rw [Valuation.map_neg])
  have h2 := (valuation_le_iff_placeOrder_le hu hd V ha' ha).1 (by rw [Valuation.map_neg])
  omega

theorem localIntersection_nonneg (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {u w : F} (huw : u ≠ w) :
    0 ≤ localIntersectionOrder k V u w := by
  unfold localIntersectionOrder
  have z0 : placeOrder₅ k V (0 : F) = 0 := by rw [placeOrder_eq_chosenPrincipalDivisor, chosenPrincipalDivisor_zero]; rfl
  by_cases hu0 : u = 0
  · subst hu0
    rw [zero_sub, placeOrder_neg hu hd, z0]
    omega
  by_cases hw0 : w = 0
  · subst hw0
    rw [sub_zero, z0]
    omega
  have hs : u - w ≠ 0 := sub_ne_zero.2 huw
  have hm := Valuation.map_sub V.1.valuation u w
  rcases le_total (V.1.valuation u) (V.1.valuation w) with h | h
  · rw [max_eq_right h] at hm
    have := (valuation_le_iff_placeOrder_le hu hd V hs hw0).1 hm
    omega
  · rw [max_eq_left h] at hm
    have := (valuation_le_iff_placeOrder_le hu hd V hs hu0).1 hm
    omega

end

end Sa
end G
end PadicSections
