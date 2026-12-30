import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem curve_valuation_algebraMap_le_one (V : C.CurvePlace₂) (c : Ω) : V.1.valuation (algebraMap Ω C.F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem eq_zero_of_curve_valuation_algebraMap_lt_one (V : C.CurvePlace₂) (c : Ω) (h : V.1.valuation (algebraMap Ω C.F c) < 1) :
    c = 0 := by
  by_contra hc
  have h1 : V.1.valuation (algebraMap Ω C.F c) * V.1.valuation (algebraMap Ω C.F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h2 : V.1.valuation (algebraMap Ω C.F c) * V.1.valuation (algebraMap Ω C.F c⁻¹) ≤
      V.1.valuation (algebraMap Ω C.F c) :=
    mul_le_of_le_one_right' (C.curve_valuation_algebraMap_le_one V c⁻¹)
  rw [h1] at h2
  exact absurd (lt_of_le_of_lt h2 h) (lt_irrefl _)

theorem algebraMap_mem_functionSubfieldOver (L : IntermediateField K Ω) {a : Ω} (ha : a ∈ L) :
    algebraMap Ω C.F a ∈ C.FunctionSubfieldOver L :=
  Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)

end Cv

end PadicSections.G.ThetaVarieties
