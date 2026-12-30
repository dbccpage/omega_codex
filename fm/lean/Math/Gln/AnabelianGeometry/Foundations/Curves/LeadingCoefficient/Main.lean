import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Multiplicative
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open PadicSections.B ExpansionCoefficientLinear LeadingCoefficientMul₂

theorem placeDivisorFourthStatement_holds : PlaceDivisorFourthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC V t f f' m m' ht hf hf'
  obtain ⟨hE, hL, hN, hvl⟩ := laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht
  refine ⟨mul_lead C ht hE hL hN hf hf', ?_⟩
  have hv0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have htm : V.1.valuation (t ^ m) ≤ V.1.valuation t ^ (-(-m)) := by rw [map_zpow₀, neg_neg]
  have h := mul_lead C ht hE hL hN hf htm
  rw [add_neg_cancel] at h
  have h1 : C.cf V t (-m) (t ^ m) = 1 := by
    have := mono C ht hE (-m); rwa [neg_neg] at this
  have hmem : f * t ^ m ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_mul, map_zpow₀]
    calc _ ≤ V.1.valuation t ^ (-m) * V.1.valuation t ^ m := mul_le_mul' hf le_rfl
      _ = 1 := by rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero]
  rw [hvl _ hmem, h, h1, mul_one]

end PadicSections.G.ThetaVarieties
