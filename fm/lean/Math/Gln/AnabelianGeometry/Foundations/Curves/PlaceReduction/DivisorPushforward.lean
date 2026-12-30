import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]

theorem mem_place_iff_nonneg_of_isDivOf₂ (hF : B.IsFunField Ω F) {f : F} {D : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F f D) (V : B.HPlace Ω F) : f ∈ V.1 ↔ 0 ≤ D V := by
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  rw [← ValuationSubring.valuation_le_one_iff, hD V t ht]
  exact zpow_le_one_iff_right_of_lt_one₀ h0 ht.1

theorem valuation_lt_one_iff_pos_of_isDivOf (hF : B.IsFunField Ω F) {f : F} {D : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F f D) (V : B.HPlace Ω F) : V.1.valuation f < 1 ↔ 0 < D V := by
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  rw [hD V t ht]
  exact zpow_lt_one_iff_right_of_lt_one₀ h0 ht.1

theorem isDivOf_unique_of_isFunField₂ (hF : B.IsFunField Ω F) {f : F} {D D' : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F f D) (hD' : B.IsDivOf Ω F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  have e := (hD V t ht).symm.trans (hD' V t ht)
  exact (zpow_right_injective₀ h0 (ne_of_lt ht.1)) e

theorem isDivOf_algebraMap_zero₈ (c : Ω) (hc : c ≠ 0) : B.IsDivOf Ω F (algebraMap Ω F c) 0 := by
  intro V t ht
  rw [Finsupp.zero_apply, zpow_zero]
  have h1 : V.1.valuation (algebraMap Ω F c) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap Ω F c⁻¹) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have h3 : V.1.valuation (algebraMap Ω F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)

theorem mapDomain_divisor_apply_eq_sum_filter (rp : B.HPlace Ω F → B.HPlace Ω F) (D : B.HDiv Ω F) (y : B.HPlace Ω F) :
    Finsupp.mapDomain rp D y = ∑ i ∈ D.support with rp i = y, D i := by
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]

end PadicSections.G.ThetaVarieties
