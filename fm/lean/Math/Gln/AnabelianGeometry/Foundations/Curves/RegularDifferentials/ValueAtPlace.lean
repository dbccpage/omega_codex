import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DualFamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.BoundingDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv.PlaceValueBasics

open PadicSections.G.ThetaVarieties PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem val_const (V : C.CurvePlace₂) {c : Ω} (hc : c ≠ 0) : V.1.valuation (algebraMap Ω C.F c) = 1 := by
  have h1 : V.1.valuation (algebraMap Ω C.F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap Ω C.F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have e : algebraMap Ω C.F c⁻¹ * algebraMap Ω C.F c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have e2 : V.1.valuation (algebraMap Ω C.F c⁻¹) * V.1.valuation (algebraMap Ω C.F c) = 1 := by
    rw [← map_mul, e, map_one]
  by_contra hne
  have hlt : V.1.valuation (algebraMap Ω C.F c) < 1 := lt_of_le_of_ne h1 hne
  have : V.1.valuation (algebraMap Ω C.F c⁻¹) * V.1.valuation (algebraMap Ω C.F c) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' h2) hlt
  rw [e2] at this
  exact lt_irrefl _ this

theorem value_eq_of_valuation_sub_lt_one₂ (V : C.CurvePlace₂) {f : C.F} {a : Ω} (h : V.1.valuation (f - algebraMap Ω C.F a) < 1) :
    C.vl V f = a := by
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨a, h⟩
  unfold Cv.vl
  rw [dif_pos hex]
  have hb := Classical.choose_spec hex
  set b := Classical.choose hex
  by_contra hne
  have hsub : algebraMap Ω C.F (a - b) = (f - algebraMap Ω C.F b) - (f - algebraMap Ω C.F a) := by
    rw [map_sub]; ring
  have hlt : V.1.valuation (algebraMap Ω C.F (a - b)) < 1 := by
    rw [hsub]
    exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt hb h)
  rw [val_const V (sub_ne_zero.2 (Ne.symm hne))] at hlt
  exact lt_irrefl _ hlt

theorem vl_mem_of_pt_of_mem_FL {L : IntermediateField K Ω} {V : C.CurvePlace₂} (hPt : C.IsRationalPointOver L V) {f : C.F}
    (hf : f ∈ C.FunctionSubfieldOver L) (hV : f ∈ V.1) : C.vl V f ∈ L := by
  obtain ⟨a, ha, h⟩ := hPt.2 f hf hV
  rw [value_eq_of_valuation_sub_lt_one₂ V h]; exact ha

theorem valuation_sub_value_lt_one_of_mem (V : C.CurvePlace₂) {f : C.F} (hV : f ∈ V.1) (hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1) :
    V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨a, ha⟩ := hex
  rw [value_eq_of_valuation_sub_lt_one₂ V ha]; exact ha

end PadicSections.G.Mv.PlaceValueBasics
