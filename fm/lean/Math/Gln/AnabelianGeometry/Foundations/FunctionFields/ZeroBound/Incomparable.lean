import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace H

open B

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_ne_zero_valuation_lt_one (V : HPlace K F) : ∃ b : F, b ≠ 0 ∧ V.1.valuation b < 1 := by
  have : ∃ a : F, a ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun a _ => h a)
  obtain ⟨a, ha⟩ := this
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation a := not_le.1 fun h => ha ((V.1.valuation_le_one_iff a).1 h)
  exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1⟩

theorem valuation_le_one_of_maximalIdeal_le (V W : HPlace K F) (h : ∀ a : F, V.1.valuation a < 1 → W.1.valuation a < 1)
    (a : F) (ha : W.1.valuation a ≤ 1) : V.1.valuation a ≤ 1 := by
  by_contra hv
  push Not at hv
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact not_lt.2 zero_le hv
  have h2 := h a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv)
  rw [map_inv₀] at h2
  have h3 : 1 < W.1.valuation a :=
    (inv_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0))).1 h2
  exact not_le.2 h3 ha

theorem valuation_eq_one_of_maximalIdeal_le (V W : HPlace K F) (h : ∀ a : F, V.1.valuation a < 1 → W.1.valuation a < 1)
    {u : F} (hu : W.1.valuation u = 1) : V.1.valuation u = 1 := by
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
  have h1 := valuation_le_one_of_maximalIdeal_le V W h u hu.le
  have h2 := valuation_le_one_of_maximalIdeal_le V W h u⁻¹ (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0))).1 h2)

theorem place_eq_of_maximalIdeal_le (V W : HPlace K F) (h : ∀ a : F, V.1.valuation a < 1 → W.1.valuation a < 1)
    (hW : ∃ t : F, IsUnif W t ∧ ∀ g : F, g ≠ 0 → ∃ n : ℤ, W.1.valuation g = W.1.valuation t ^ n) :
    V = W := by
  obtain ⟨t, ht, hdisc⟩ := hW
  have ht0 : W.1.valuation t ≠ 0 := Voc_unif_ne_zero W ht
  have htpos : 0 < W.1.valuation t := zero_lt_iff.2 ht0
  have hfac : ∀ g : F, g ≠ 0 → ∀ n : ℤ, W.1.valuation g = W.1.valuation t ^ n →
      V.1.valuation g = V.1.valuation t ^ n := by
    intro g hg n hn
    have htne : t ≠ 0 := (Valuation.ne_zero_iff _).1 ht0
    have hu : W.1.valuation (g * t ^ (-n)) = 1 := by
      rw [map_mul, map_zpow₀, hn, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero]
    have hu' := valuation_eq_one_of_maximalIdeal_le V W h hu
    have : g = g * t ^ (-n) * t ^ n := by
      rw [mul_assoc, ← zpow_add₀ htne, neg_add_cancel, zpow_zero, mul_one]
    rw [this, map_mul, hu', one_mul, map_zpow₀]
  have hVt : V.1.valuation t < 1 := by
    obtain ⟨b, hb0, hb1⟩ := exists_ne_zero_valuation_lt_one V
    obtain ⟨j, hj⟩ := hdisc b hb0
    have hj0 : 0 < j := by
      have := h b hb1
      rwa [hj, zpow_lt_one_iff_right_of_lt_one₀ htpos ht.1] at this
    have hVb := hfac b hb0 j hj
    have hle : V.1.valuation t ≤ 1 := valuation_le_one_of_maximalIdeal_le V W h t ht.1.le
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · rw [heq, one_zpow] at hVb
      exact absurd hVb (ne_of_lt hb1)
  have hVt0 : 0 < V.1.valuation t := by
    have htne : t ≠ 0 := (Valuation.ne_zero_iff _).1 ht0
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 htne)
  apply Subtype.ext
  ext a
  constructor
  · intro ha
    rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
    by_contra hw
    push Not at hw
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at hw; exact not_lt.2 zero_le hw
    obtain ⟨k, hk⟩ := hdisc a ha0
    have hk0 : k < 0 := by rwa [hk, one_lt_zpow_iff_right_of_lt_one₀ htpos ht.1] at hw
    have hVa := hfac a ha0 k hk
    have : 1 < V.1.valuation a := by
      rw [hVa]; exact (one_lt_zpow_iff_right_of_lt_one₀ hVt0 hVt).2 hk0
    exact not_le.2 this ha
  · intro ha
    rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
    exact valuation_le_one_of_maximalIdeal_le V W h a ha

theorem exists_separating_two_places (V W : HPlace K F) (hVW : V ≠ W)
    (hV : ∃ t : F, IsUnif V t ∧ ∀ g : F, g ≠ 0 → ∃ n : ℤ, V.1.valuation g = V.1.valuation t ^ n)
    (hW : ∃ t : F, IsUnif W t ∧ ∀ g : F, g ≠ 0 → ∃ n : ℤ, W.1.valuation g = W.1.valuation t ^ n) :
    ∃ z : F, V.1.valuation z < 1 ∧ 1 < W.1.valuation z := by
  have h1 : ∃ a : F, V.1.valuation a < 1 ∧ 1 ≤ W.1.valuation a := by
    by_contra hn
    push Not at hn
    exact hVW (place_eq_of_maximalIdeal_le V W hn hW)
  have h2 : ∃ a : F, W.1.valuation a < 1 ∧ 1 ≤ V.1.valuation a := by
    by_contra hn
    push Not at hn
    exact hVW (place_eq_of_maximalIdeal_le W V hn hV).symm
  obtain ⟨y₁, hy₁V, hy₁W⟩ := h1
  obtain ⟨y₂, hy₂W, hy₂V⟩ := h2
  have hy₂ : V.1.valuation y₂ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hy₂V)
  have hy₂0 : y₂ ≠ 0 := (Valuation.ne_zero_iff _).1 hy₂
  have hy₂W0 : 0 < W.1.valuation y₂ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy₂0)
  refine ⟨y₁ / y₂, ?_, ?_⟩
  · rw [map_div₀]
    exact lt_of_le_of_lt (div_le_of_le_mul₀ zero_le zero_le (le_mul_of_one_le_right zero_le hy₂V)) hy₁V
  · rw [map_div₀, lt_div_iff₀ hy₂W0, one_mul]
    exact lt_of_lt_of_le hy₂W hy₁W

end
end H
end PadicSections
