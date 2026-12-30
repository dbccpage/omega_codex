import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem placeValue_zero (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) :
    C.vl V 0 = 0 := by
  have := C.placeValue_algebraMap₂ hF hΩ V 0
  rwa [map_zero] at this

theorem placeValue_one_eq_one (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) :
    C.vl V 1 = 1 := by
  have := C.placeValue_algebraMap₂ hF hΩ V 1
  rwa [map_one] at this

theorem placeValue_neg₂ (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f : C.F}
    (hf : f ∈ V.1) : C.vl V (-f) = -C.vl V f := by
  apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V
  have e : -f - algebraMap Ω C.F (-C.vl V f) = -(f - algebraMap Ω C.F (C.vl V f)) := by
    rw [map_neg]; ring
  rw [e, Valuation.map_neg]
  exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hf

theorem inv_mem_and_placeValue_inv_of_ne_zero (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f : C.F}
    (hf : f ∈ V.1) (h0 : C.vl V f ≠ 0) : f⁻¹ ∈ V.1 ∧ C.vl V f⁻¹ = (C.vl V f)⁻¹ := by
  have hs := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hf
  have ha : V.1.valuation (algebraMap Ω C.F (C.vl V f)) = 1 := PadicSections.G.UniformizerValuationBounds.vc V h0
  have hv : V.1.valuation f = 1 := by
    have e : f = algebraMap Ω C.F (C.vl V f) + (f - algebraMap Ω C.F (C.vl V f)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left, ha]
    rw [ha]; exact hs
  have hf0 : f ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hv; exact zero_ne_one hv
  have hi : f⁻¹ ∈ V.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hv, inv_one]
  refine ⟨hi, ?_⟩
  have hm := C.placeValue_mul₃ hF hΩ V hf hi
  rw [mul_inv_cancel₀ hf0, C.placeValue_one_eq_one hF hΩ V] at hm
  exact (eq_inv_of_mul_eq_one_right hm.symm)

end Cv

end PadicSections.G.ThetaVarieties
