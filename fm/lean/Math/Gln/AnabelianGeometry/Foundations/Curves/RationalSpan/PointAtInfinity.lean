import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.CoefficientsAtInfinity

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem infinityRationalBaseChange_of_coefficients (hCf : CurveWithFormSecondClause) : InfinityRationalBaseChange := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 L
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain hCf p K k Ω hp hU C hC0
  have hpt : C.IsRationalPointOver ⊥ C.inf := hC0.2.2.2.2.2.2.2.1
  obtain ⟨t, htF, htu⟩ := hpt.1
  refine ⟨⟨t, FL_mono_of_le C bot_le htF, htu⟩, fun f hf hfV => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hf
  have hyR := C.isBaseCombination_of_mem_closure L hy
  have hzR := C.isBaseCombination_of_mem_closure L hz
  by_cases hz0 : z = 0
  · refine ⟨0, L.zero_mem, ?_⟩
    rw [hz0, div_zero, map_zero, sub_zero, map_zero]; exact zero_lt_one
  obtain ⟨r, hr⟩ := Cv.exists_valuation_sub_algebraMap_lt_one_of_isUnif hc htu hfV
  obtain ⟨m, hm, hmax⟩ := Cv.exists_leading_laurentCoeff_ne_zero hc htu hz0
  refine ⟨r, ?_, hr⟩
  have hvz : C.inf.1.valuation z ≤ C.inf.1.valuation t ^ (-m) :=
    ((hc C.inf t htu).2.2.1 z m).2 hmax
  have hzpos : 0 < C.inf.1.valuation z := zero_lt_iff.2 (by
    rw [Ne, Valuation.zero_iff]; exact hz0)
  set w := (-r) • z + y with hw
  have hw' : w = (y / z - algebraMap Ω C.F r) * z := by
    rw [hw, Algebra.smul_def, sub_mul, div_mul_cancel₀ _ hz0, map_neg]; ring
  have hwv : C.inf.1.valuation w < C.inf.1.valuation t ^ (-m) := by
    rw [hw', map_mul]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_left hzpos hr) hvz
  have hw1 := Cv.valuation_le_zpow_succ_of_lt_zpow₂ htu w (-m) hwv
  have hcw : C.cf C.inf t m w = 0 :=
    ((hc C.inf t htu).2.2.1 w (m - 1)).1 (by rwa [show -(m - 1) = -m + 1 by ring]) m (by omega)
  have hlin := (hc C.inf t htu).2.1 m (-r) z y
  rw [← hw, hcw] at hlin
  have hyL := laurentCoeff_inf_mem_of_isBaseCombination p K k Ω hp hU C hC0 hc L htF htu hyR m
  have hzL := laurentCoeff_inf_mem_of_isBaseCombination p K k Ω hp hU C hC0 hc L htF htu hzR m
  have hrq : r = C.cf C.inf t m y / C.cf C.inf t m z := by
    field_simp
    linear_combination hlin
  rw [hrq]; exact L.div_mem hyL hzL

end PadicSections.G.ThetaVarieties
