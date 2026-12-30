import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.ReductionAtInfinity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.Statement
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.ValueAtPlace

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem inv_mem_of_value_ne_zero {C : Cv K Ω} (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) {f : C.F}
    (hf : f ∈ V.1) (h0 : C.vl V f ≠ 0) : f⁻¹ ∈ V.1 := by
  have hle : V.1.valuation f ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hf
  have hne : ¬ V.1.valuation f < 1 := fun hlt => h0 (PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C V f 0 (by simpa using hlt))
  have h1 : V.1.valuation f = 1 := le_antisymm hle (not_lt.mp hne)
  apply (ValuationSubring.valuation_le_one_iff _ _).mp
  rw [map_inv₀, h1, inv_one]

def ValueSubfieldAtPlace {C : Cv K Ω} (hF : B.IsFunField Ω C.F) (L : IntermediateField K Ω) (V : C.CurvePlace₂) :
    Subfield Ω where
  carrier := {a | ∃ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 ∧ a = C.vl V f}
  zero_mem' := ⟨0, zero_mem _, zero_mem _, by
    have := PlaceValueLinearity.value_algebraMap₃ C V 0; rw [map_zero] at this; exact this.symm⟩
  one_mem' := ⟨1, one_mem _, one_mem _, by
    have := PlaceValueLinearity.value_algebraMap₃ C V 1; rw [map_one] at this; exact this.symm⟩
  add_mem' := by
    rintro a b ⟨f, hf, hfV, rfl⟩ ⟨g, hg, hgV, rfl⟩
    exact ⟨f + g, add_mem hf hg, add_mem hfV hgV, (PlaceValueLinearity.value_add₂ C hF V f g hfV hgV).symm⟩
  mul_mem' := by
    rintro a b ⟨f, hf, hfV, rfl⟩ ⟨g, hg, hgV, rfl⟩
    exact ⟨f * g, mul_mem hf hg, mul_mem hfV hgV, (PlaceValueLinearity.value_mul₃ C hF V f g hfV hgV).symm⟩
  neg_mem' := by
    rintro a ⟨f, hf, hfV, rfl⟩
    exact ⟨-f, neg_mem hf, neg_mem hfV, (value_neg_of_regular C hF V f hfV).symm⟩
  inv_mem' := by
    rintro a ⟨f, hf, hfV, rfl⟩
    by_cases h0 : C.vl V f = 0
    · rw [h0, inv_zero]
      exact ⟨0, zero_mem _, zero_mem _, by
        have := PlaceValueLinearity.value_algebraMap₃ C V 0; rw [map_zero] at this; exact this.symm⟩
    · have hi := inv_mem_of_value_ne_zero hF V hfV h0
      exact ⟨f⁻¹, inv_mem hf, hi, (value_inv_of_regular C hF V f hfV hi).symm⟩

theorem exists_value_eq_of_mem_pointField {C : Cv K Ω} (hF : B.IsFunField Ω C.F) (L : IntermediateField K Ω)
    (V : C.CurvePlace₂) {a : Ω} (ha : a ∈ C.ptF L V) : ∃ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 ∧ a = C.vl V f := by
  let S := ValueSubfieldAtPlace hF L V
  have hK : ∀ c : K, algebraMap K Ω c ∈ S := fun c => by
    refine ⟨algebraMap Ω C.F (algebraMap K Ω c), Subfield.subset_closure (Or.inr ⟨_, L.algebraMap_mem c, rfl⟩),
      V.2.1 _, (PlaceValueLinearity.value_algebraMap₃ C V _).symm⟩
  have hle : C.ptF L V ≤ S.toIntermediateField hK := by
    unfold Cv.ptF
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, hfV, rfl⟩)
    · exact ⟨algebraMap Ω C.F x, Subfield.subset_closure (Or.inr ⟨x, hx, rfl⟩), V.2.1 _,
        (PlaceValueLinearity.value_algebraMap₃ C V x).symm⟩
    · exact ⟨f, hf, hfV, rfl⟩
  exact hle ha

end

end PadicSections.G.Mv
