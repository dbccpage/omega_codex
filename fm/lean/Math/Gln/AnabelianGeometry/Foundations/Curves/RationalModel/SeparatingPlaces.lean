import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Uniformizers

noncomputable section

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.SpanGeneration PadicSections.G.SecondOrderCongruence

def CongruentAtTwoPlaces {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V W : B.HPlace Ω F) :
    Submodule Ω F where
  carrier := {x | ∃ a : Ω, V.1.valuation (x - algebraMap Ω F a) < 1 ∧
    W.1.valuation (x - algebraMap Ω F a) < 1}
  add_mem' := by
    rintro x y ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨a + b, ?_, ?_⟩ <;>
    · have e : x + y - algebraMap Ω F (a + b) =
          (x - algebraMap Ω F a) + (y - algebraMap Ω F b) := by rw [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ‹_› ‹_›)
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨a, ha, ha'⟩
    have e : c • x - algebraMap Ω F (c * a) = algebraMap Ω F c * (x - algebraMap Ω F a) := by
      rw [Algebra.smul_def, map_mul]; ring
    refine ⟨c * a, ?_, ?_⟩
    · rw [e, map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans_lt ha
    · rw [e, map_mul]
      exact (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (W.2.1 c))).trans_lt ha'

theorem formSeparatesPlaces_holds : FormSeparatesPlaces := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd
  haveI : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, hg, hg1, -, -, -, -, -, -, -, hsp⟩ := hmd
  intro V W hVW
  by_contra hne
  obtain ⟨ti, hti⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 C.inf
  have hpos : (0 : ℤ) < ((2 * C.g : ℕ) : ℤ) := by push_cast; omega
  obtain ⟨f, hf0, hfn, hfL, hv⟩ := exists_rational_function_exact_pole_at_inf C hF hg hsp hti (2 * C.g) (by push_cast; linarith)
  have norms_le_uniformBound : 1 < C.inf.1.valuation f := by
    rw [hv]
    have := (PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ hti (m := -(((2 * C.g : ℕ)) : ℤ)) (n := 0)).not.2
      (by omega)
    rw [zpow_zero] at this
    exact lt_of_not_ge this
  have hreg : ∀ U : C.CurvePlace₂, ¬ U = C.inf → f ∈ U.1 := by
    intro U hU'
    obtain ⟨tU, htU⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 U
    have := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp hfL) U tU htU
    rw [nInf_apply_of_ne₂ C hU', neg_zero, zpow_zero] at this
    exact (U.1.valuation_le_one_iff _).1 this
  by_cases hW : W = C.inf
  · have hV : ¬ V = C.inf := fun h => hne (h.trans hW.symm)
    have hu : C.inf.1.valuation f⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ norms_le_uniformBound
    rw [← hW] at hu
    have huW : f⁻¹ ∈ W.1 := (W.1.valuation_le_one_iff _).1 hu.le
    obtain ⟨huV, hvl⟩ := hVW f⁻¹ (inv_mem hf0) huW
    have h0 : C.vl W f⁻¹ = 0 := C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF ‹_› W (by rw [map_zero, sub_zero]; exact hu)
    have h1 := C.valuation_sub_placeValue_lt_one_of_mem hF ‹_› V huV
    rw [hvl, h0, map_zero, sub_zero] at h1
    have h2 : V.1.valuation f ≤ 1 := (V.1.valuation_le_one_iff _).2 (hreg V hV)
    have h3 : V.1.valuation f * V.1.valuation f⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hfn, map_one]
    have h4 : V.1.valuation f * V.1.valuation f⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h2) h1
    rw [h3] at h4; exact lt_irrefl _ h4
  by_cases hV : V = C.inf
  · obtain ⟨hfV, -⟩ := hVW f hf0 (hreg W hW)
    rw [hV] at hfV
    exact absurd ((C.inf.1.valuation_le_one_iff _).2 hfV) (not_le.2 norms_le_uniformBound)
  obtain ⟨tV, htV⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  obtain ⟨tW, htW⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 W
  have hWV : ¬ W = V := fun h => hne h.symm
  have hdeg : 2 * (C.g : ℤ) - 1 <
      B.HDiv.deg (C.nInf ((2 * C.g + 2 : ℕ) : ℤ) - Finsupp.single V 1) := by
    rw [PadicSections.G.RiemannRochInterpolation.deg_sub, PadicSections.G.RiemannRochInterpolation.deg_single, place_deg_eq_one₃ hF, Cv.nInf, deg_zsmul_single_one hF]
    push_cast; linarith
  obtain ⟨h, h1, h2⟩ := drop hF hg _ W hdeg
  have hDV : (C.nInf ((2 * C.g + 2 : ℕ) : ℤ) - Finsupp.single V 1 : C.Dv) V = -1 := by
    rw [Finsupp.coe_sub, Pi.sub_apply, nInf_apply_of_ne₂ C hV, Finsupp.single_eq_same]; ring
  have hDW : (C.nInf ((2 * C.g + 2 : ℕ) : ℤ) - Finsupp.single V 1 : C.Dv) W = 0 := by
    rw [Finsupp.coe_sub, Pi.sub_apply, nInf_apply_of_ne₂ C hW, Finsupp.single_eq_of_ne hWV]; ring
  have hn := notin htW h1 h2
  rw [hDW, neg_zero, zero_add] at hn
  have hv1 : V.1.valuation h < 1 := by
    have := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp h1) V tV htV
    rw [hDV, show (-(-1 : ℤ)) = 1 by norm_num, zpow_one] at this
    exact lt_of_le_of_lt this htV.1
  have hS : h ∉ CongruentAtTwoPlaces V W := by
    rintro ⟨a, ha, ha'⟩
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, sub_zero] at ha'
      exact hn (by rw [zpow_one]; exact htW.2 h ha')
    · have hlt : V.1.valuation (algebraMap Ω C.F a) < 1 := by
        have e : algebraMap Ω C.F a = h - (h - algebraMap Ω C.F a) := by ring
        rw [e]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hv1 ha)
      rw [valuation_const_eq_one V ha0] at hlt; exact lt_irrefl _ hlt
  have hle : B.LSp (C.nInf ((2 * C.g + 2 : ℕ) : ℤ) - Finsupp.single V 1) ≤
      B.LSp (C.nInf ((2 * C.g + 2 : ℕ) : ℤ)) :=
    mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
  obtain ⟨e, he0, he1, he2⟩ := span_gen _ _ (hsp (2 * C.g + 2)) _ (hle h1) hS
  have heW : e ∈ W.1 := by
    have := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp he1) W tW htW
    rw [nInf_apply_of_ne₂ C hW, neg_zero, zpow_zero] at this
    exact (W.1.valuation_le_one_iff _).1 this
  obtain ⟨heV, hvl⟩ := hVW e he0 heW
  apply he2
  refine ⟨C.vl W e, ?_, C.valuation_sub_placeValue_lt_one_of_mem hF ‹_› W heW⟩
  rw [← hvl]; exact C.valuation_sub_placeValue_lt_one_of_mem hF ‹_› V heV

end PadicSections.G.ThetaVarieties
