import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.BasePointFree
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ReductionData

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem mem_riemannRochSpace_sub_single_of_value_eq_zero (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {D : C.Dv} {V : C.CurvePlace₂}
    (hDV : D V = 0) {f : C.F} (hf : f ∈ B.LSp D) (hfV : f ∈ V.1) (h0 : C.vl V f = 0) :
    f ∈ B.LSp (D - Finsupp.single V 1) := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃] at hf ⊢
  intro W t ht
  by_cases hW : W = V
  · subst hW
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDV, zero_sub, neg_neg, zpow_one]
    have hs := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ W hfV
    rw [h0, map_zero, sub_zero] at hs
    exact ht.2 f hs
  · rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hW), sub_zero]
    exact hf W t ht

theorem value_eq_zero_of_mem_riemannRochSpace_sub_single (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {D : C.Dv} {V : C.CurvePlace₂}
    (hDV : D V = 0) {f : C.F} (hf : f ∈ B.LSp (D - Finsupp.single V 1)) :
    f ∈ V.1 ∧ C.vl V f = 0 := by
  haveI := hΩ
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have h := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf) V t ht
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDV, zero_sub, neg_neg, zpow_one] at h
  have hlt := lt_of_le_of_lt h ht.1
  refine ⟨(V.1.valuation_le_one_iff _).1 hlt.le, C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V ?_⟩
  rw [map_zero, sub_zero]; exact hlt

theorem mem_place_of_mem_riemannRochSpace_of_apply_eq_zero (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {D : C.Dv} {V : C.CurvePlace₂} (hDV : D V = 0) {f : C.F}
    (hf : f ∈ B.LSp D) : f ∈ V.1 := by
  haveI := hΩ
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have h := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf) V t ht
  rw [hDV, neg_zero, zpow_zero] at h
  exact (V.1.valuation_le_one_iff _).1 h

theorem algebraMap_mem_riemannRochSpace_of_nonneg (hF : B.IsFunField Ω C.F) {D : C.Dv} (hD : 0 ≤ D) (c : Ω) :
    algebraMap Ω C.F c ∈ B.LSp D := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
  intro W t ht
  have h0 : 0 < W.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero W ht)
  have h1 : 1 ≤ W.1.valuation t ^ (-(D W)) :=
    one_le_zpow_of_nonpos₀ h0 ht.1.le (by have := hD W; simp at this; omega)
  exact le_trans ((W.1.valuation_le_one_iff _).2 (W.2.1 c)) h1

end Cv

end PadicSections.G.ThetaVarieties
