import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.OrderStatement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_valuation_algebraMap (P : HPlace k F) {c : k} (hc : c ≠ 0) : P.1.valuation (algebraMap k F c) = 1 := by
  have h1 : P.1.valuation (algebraMap k F c) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 c)
  have h2 : P.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 c⁻¹)
  have h3 : P.1.valuation (algebraMap k F c) * P.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : P.1.ValueGroup) = _ := h3.symm
    _ ≤ P.1.valuation (algebraMap k F c) * 1 := mul_le_mul' (le_refl _) h2
    _ = _ := mul_one _

theorem place_value_unique₃ (P : HPlace k F) {a : F} {c₁ c₂ : k} (h1 : Val P a c₁) (h2 : Val P a c₂) : c₁ = c₂ := by
  by_contra hne
  have hs : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have e : algebraMap k F (c₁ - c₂) = (a - algebraMap k F c₂) - (a - algebraMap k F c₁) := by
    rw [map_sub]; ring
  have hv := place_valuation_algebraMap P hs
  rw [e] at hv
  have hlt : P.1.valuation ((a - algebraMap k F c₂) - (a - algebraMap k F c₁)) < 1 :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
  rw [hv] at hlt
  exact lt_irrefl _ hlt

theorem valuation_eq_one_of_value_ne_zero₂ (P : HPlace k F) {a : F} {c : k} (h : Val P a c) (hc : c ≠ 0) : P.1.valuation a = 1 := by
  have e : a = (a - algebraMap k F c) + algebraMap k F c := by ring
  have hv := place_valuation_algebraMap P hc
  have h' : P.1.valuation (a - algebraMap k F c) < P.1.valuation (algebraMap k F c) := by
    rw [hv]; exact h
  rw [e, Valuation.map_add_eq_of_lt_right _ h', hv]

theorem isUnif_ne_zero₄ (P : HPlace k F) {π : F} (h : IsUnif P π) : π ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ : ∃ x, x ∉ P.1 := by
    by_contra hc
    push Not at hc
    exact P.2.2 (eq_top_iff.mpr fun x _ => hc x)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx P.1.zero_mem
  have hvx : 1 < P.1.valuation x := by
    rw [← not_le, P.1.valuation_le_one_iff]; exact hx
  have hvi : P.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvx
  have := h.2 x⁻¹ hvi
  rw [map_zero] at this
  have h0 : P.1.valuation x⁻¹ = 0 := le_antisymm this zero_le
  rw [map_eq_zero] at h0
  exact inv_ne_zero hx0 h0

theorem isUnif_valuation_pos (P : HPlace k F) {π : F} (h : IsUnif P π) : 0 < P.1.valuation π := by
  rw [zero_lt_iff, ne_eq, map_eq_zero]; exact isUnif_ne_zero₄ P h

theorem mem_place_iff_divisor_nonneg (P : HPlace k F) {π f : F} {E : HDiv k F} (h : IsUnif P π) (hE : IsDivOf k F f E) :
    f ∈ P.1 ↔ 0 ≤ E P := by
  rw [← P.1.valuation_le_one_iff, hE P π h]
  exact zpow_le_one_iff_right_of_lt_one₀ (isUnif_valuation_pos P h) h.1

end PadicSections.G.LocalCurveModels.Q.DeL
