import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.ApproximationAtPlace

noncomputable section

namespace PadicSections
namespace H

open B Filter

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_inv_one_add_pow_mul_le (W : HPlace K F) (t0 u y : F) (N : ℕ)
    (hp : 0 < W.1.valuation t0) (h1 : W.1.valuation t0 < 1) (a b : ℤ)
    (ha : W.1.valuation u = W.1.valuation t0 ^ a) (hu : 1 < W.1.valuation u)
    (hb : W.1.valuation y = W.1.valuation t0 ^ b) (s : ℕ) (hs1 : 1 ≤ s) (hs : (N : ℤ) ≤ b + s) :
    W.1.valuation ((1 + u ^ s)⁻¹ * y) ≤ W.1.valuation t0 ^ N := by
  have hus : 1 < W.1.valuation (u ^ s) := by
    rw [map_pow]; exact one_lt_pow₀ hu (by omega)
  have hadd : W.1.valuation (1 + u ^ s) = W.1.valuation (u ^ s) :=
    Valuation.map_add_eq_of_lt_right _ (by rwa [map_one])
  have ha0 : a < 0 := by
    by_contra hc
    push Not at hc
    exact absurd (ha ▸ zpow_le_one₀ hp h1.le hc) (not_le.2 hu)
  have e : W.1.valuation ((1 + u ^ s)⁻¹ * y) = W.1.valuation t0 ^ (-(a * s) + b) := by
    rw [map_mul, map_inv₀, hadd, map_pow, ha, hb, zpow_add₀ (ne_of_gt hp), zpow_neg, zpow_mul,
      zpow_natCast]
  rw [e, ← zpow_natCast]
  apply zpow_le_zpow_right_of_le_one₀ hp h1.le
  nlinarith

theorem eventually_valuation_inv_one_add_pow_mul_le (hd : AllPlacesDiscrete K F) (W : HPlace K F) (u : F)
    (hu : 1 < W.1.valuation u) (y : F) (N : ℕ) :
    ∀ᶠ s in atTop, ∀ t : F, IsUnif W t → W.1.valuation ((1 + u ^ s)⁻¹ * y) ≤ W.1.valuation t ^ N := by
  obtain ⟨t0, ht0, hD⟩ := hd W
  have hp := valuation_pos_of_isUnif₉ ht0
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [map_zero] at hu; exact not_lt.2 zero_le hu
  obtain ⟨a, ha⟩ := hD u hu0
  by_cases hy : y = 0
  · exact Eventually.of_forall fun s t _ => by simp [hy]
  obtain ⟨b, hb⟩ := hD y hy
  filter_upwards [eventually_ge_atTop (max 1 (N - b).toNat)] with s hs t ht
  rw [← valuation_eq_of_isUnif₂₁ ht0 ht]
  exact valuation_inv_one_add_pow_mul_le W t0 u y N hp ht0.1 a b ha hu hb s (le_of_max_le_left hs) (by omega)

end

theorem placeWeakApproximation_of_placeSeparation₂ (hsep : PlaceSeparation) : PlaceWeakApproximation := by
  intro K F _ _ _ hd S V ι _ y N
  obtain ⟨u, hV, hW⟩ := hsep K F hd S V
  have hev : ∀ᶠ s in atTop, 1 ≤ s ∧ ∀ W ∈ S, W ≠ V → ∀ i : ι, ∀ t : F, IsUnif W t →
      W.1.valuation ((1 + u ^ s)⁻¹ * y i) ≤ W.1.valuation t ^ N := by
    refine (eventually_ge_atTop 1).and ?_
    rw [eventually_all_finset]
    intro W hWS
    by_cases hWV : W = V
    · exact Eventually.of_forall fun _ h => absurd hWV h
    · filter_upwards [eventually_all.2 fun i => eventually_valuation_inv_one_add_pow_mul_le hd W u (hW W hWS hWV) (y i) N]
        with s hs _ i t ht using hs i t ht
  obtain ⟨s, hs1, hs⟩ := hev.exists
  exact ⟨(1 + u ^ s)⁻¹, valuation_inv_one_add_pow_sub_one_lt V u hV s hs1, hs⟩

theorem placeWeakApproximation_of_placeSeparation (hsep : PlaceSeparation) : PlaceWeakApproximation :=
  placeWeakApproximation_of_placeSeparation₂ hsep

end H
end PadicSections
