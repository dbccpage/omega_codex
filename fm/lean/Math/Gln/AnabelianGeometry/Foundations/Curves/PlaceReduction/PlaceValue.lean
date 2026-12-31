import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.LeadingCoefficient
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Uniqueness
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem valuation_sub_placeValue_lt_one_of_mem (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f : C.F}
    (hf : f ∈ V.1) : V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have hex := PadicSections.G.LaurentExpansionInduction.resid V hF hΩ ht hf
  unfold Cv.vl
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f : C.F} {a : Ω}
    (h : V.1.valuation (f - algebraMap Ω C.F a) < 1) : C.vl V f = a := by
  have hf : f ∈ V.1 := by
    rw [← ValuationSubring.valuation_le_one_iff]
    have e : f = (f - algebraMap Ω C.F a) + algebraMap Ω C.F a := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le h.le ?_)
    exact PadicSections.G.UniformizerValuationBounds.vc_le V a
  have h1 := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hf
  apply PadicSections.G.LaurentExpansionUniqueness.const_eq V
  have e : algebraMap Ω C.F (C.vl V f) - algebraMap Ω C.F a =
      (f - algebraMap Ω C.F a) - (f - algebraMap Ω C.F (C.vl V f)) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h1)

theorem placeValue_algebraMap₂ (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) (a : Ω) :
    C.vl V (algebraMap Ω C.F a) = a :=
  C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V (by rw [sub_self, map_zero]; exact zero_lt_one)

theorem placeValue_add₂ (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f g : C.F}
    (hf : f ∈ V.1) (hg : g ∈ V.1) : C.vl V (f + g) = C.vl V f + C.vl V g := by
  apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V
  have e : f + g - algebraMap Ω C.F (C.vl V f + C.vl V g) =
      (f - algebraMap Ω C.F (C.vl V f)) + (g - algebraMap Ω C.F (C.vl V g)) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hf) (C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hg))

theorem placeValue_mul₃ (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f g : C.F}
    (hf : f ∈ V.1) (hg : g ∈ V.1) : C.vl V (f * g) = C.vl V f * C.vl V g := by
  apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V
  have e : f * g - algebraMap Ω C.F (C.vl V f * C.vl V g) =
      f * (g - algebraMap Ω C.F (C.vl V g)) +
        algebraMap Ω C.F (C.vl V g) * (f - algebraMap Ω C.F (C.vl V f)) := by
    rw [map_mul]; ring
  rw [e]
  have hf1 : V.1.valuation f ≤ 1 := (V.1.valuation_le_one_iff _).2 hf
  have hb1 := PadicSections.G.UniformizerValuationBounds.vc_le V (C.vl V g)
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hf1) (C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hg)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hb1) (C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hf)

theorem inv_mem_and_placeValue_inv_eq_zero_of_notMem (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f : C.F}
    (hf : f ∉ V.1) : f⁻¹ ∈ V.1 ∧ C.vl V f⁻¹ = 0 := by
  have h1 : 1 < V.1.valuation f := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hf
  have h2 : V.1.valuation f⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  refine ⟨(V.1.valuation_le_one_iff _).1 h2.le, C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V ?_⟩
  rw [map_zero, sub_zero]; exact h2

end Cv

end PadicSections.G.ThetaVarieties
