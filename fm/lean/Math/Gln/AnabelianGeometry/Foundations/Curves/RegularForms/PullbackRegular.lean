import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularForms.PullbackSpan

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.H

theorem regular_iff_pullback_regular : BSplitA_PullHolo := by
  intro p l k F E _ _ _ _ _ _ _ _ _ hp hl hlp hF hE c η
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [c.deg]; exact hl.pos)
  obtain ⟨-, hU, hD, -⟩ := CBaseT_base k F hF
  obtain ⟨-, hU', hD', -⟩ := CBaseT_base k E hE
  set ι := algebraMap F E with hι
  have hpull : ∀ h t : F, pull E (h • dd (k := k) t) = ι h • dd (k := k) (ι t) := by
    intro h t
    rw [map_smul, algebraMap_smul]
    congr 1
    exact KaehlerDifferential.map_D k k F E t
  have hloc : ∀ (W : HPlace k E) (s : E), IsUnif W s → ∀ t : F, IsUnif (PlaceRestriction₄ W) t →
      ∃ (φ : E →ₐ[k] LaurentSeries k) (u : E), IsLaurentExpansionAt W s φ ∧
        dd (k := k) (ι t) = u • dd (k := k) s ∧
        ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ (ι t)).coeff (n + 1) := by
    intro W s hs t ht
    obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k E hE W s hs
    obtain ⟨u, hu, hcu⟩ := laurentExpansion_auxiliary_holds k E hE W s φ hφ (ι t)
    exact ⟨φ, u, hφ, hu, hcu⟩
  have hint : ∀ (W : HPlace k E) (a : F), (PlaceRestriction₄ W).1.valuation a ≤ 1 →
      W.1.valuation (ι a) ≤ 1 := by
    intro W a ha
    exact (ValuationSubring.valuation_le_one_iff _ _).2
      ((mem_placeRestriction_iff W a).1 ((ValuationSubring.valuation_le_one_iff _ _).1 ha))
  rw [mem_holo_iff_formIn_zero, mem_holo_iff_formIn_zero]
  constructor
  · intro hEf V t ht
    obtain ⟨-, hall⟩ := differential_unif_ne_zero_and_spans hF ht
    obtain ⟨h, rfl⟩ := hall η
    refine ⟨h, rfl, ?_⟩
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    by_contra hbad
    have hh0 : h ≠ 0 := by rintro rfl; simp at hbad
    have ht0 : t ≠ 0 := ne_zero_of_isUnif₁₄ ht
    obtain ⟨W, rfl⟩ := exists_placeRestriction_eq (F' := E) V
    obtain ⟨s, hs⟩ := hU' W
    obtain ⟨φ, u, hφ, hu, hcu⟩ := hloc W s hs t ht
    obtain ⟨e, he0, he⟩ := exists_placeOrder_algebraMap_eq_mul hU hD hU' hD' W
    have hek := cyclicCoverRamification_unit hp hl hlp hF hE c W e he0 he
    have hιt : ι t ≠ 0 := (_root_.map_ne_zero _).2 ht0
    have hvt : W.1.valuation (ι t) = W.1.valuation s ^ e.toNat := by
      rw [valuation_eq_zpow_placeOrder₂ hU' hD' hιt W hs, he t ht0, placeOrder_of_isUnif hU hD ht, mul_one, ← zpow_natCast,
        Int.toNat_of_nonneg he0.le]
    have norms_le_uniformBound := valuation_pow_lt_valuation_derivative hφ hek hvt hcu
    obtain ⟨h', hh', hv'⟩ := hEf W s hs
    rw [hpull, hu, smul_smul] at hh'
    have hsne := (differential_unif_ne_zero_and_spans hE hs).1
    have heq : h' = ι h * u := by
      have h2 : (ι h * u - h') • dd (k := k) s = 0 := by rw [sub_smul, hh', sub_self]
      exact (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hsne)).symm
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv'
    rw [heq, map_mul] at hv'
    have hinv : (PlaceRestriction₄ W).1.valuation h⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 hbad)
    have h3 : W.1.valuation (ι h⁻¹) ≤ W.1.valuation (ι t) :=
      (comap_algebraMap_valuation_le_iff₂ W.1 ht0).1 (ht.2 _ hinv)
    rw [map_inv₀, map_inv₀, hvt] at h3
    have hιh : 0 < W.1.valuation (ι h) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hh0))
    have h4 : (W.1.valuation (ι h))⁻¹ < W.1.valuation u := lt_of_le_of_lt h3 norms_le_uniformBound
    have h5 : 1 < W.1.valuation (ι h) * W.1.valuation u := by
      have := mul_lt_mul_of_pos_left h4 hιh
      rwa [mul_inv_cancel₀ (ne_of_gt hιh)] at this
    exact absurd hv' (not_le.2 h5)
  · intro hFf W s hs
    obtain ⟨t, ht⟩ := hU (PlaceRestriction₄ W)
    obtain ⟨h, hh, hv⟩ := hFf (PlaceRestriction₄ W) t ht
    obtain ⟨φ, u, hφ, hu, hcu⟩ := hloc W s hs t ht
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv ⊢
    have hut : W.1.valuation u ≤ 1 := valuation_derivative_le_one hφ (hint W t ht.1.le) hcu
    refine ⟨ι h * u, ?_, ?_⟩
    · rw [hh, hpull, hu, smul_smul]
    · rw [map_mul]
      exact mul_le_one' (hint W h hv) hut

end G
end PadicSections
