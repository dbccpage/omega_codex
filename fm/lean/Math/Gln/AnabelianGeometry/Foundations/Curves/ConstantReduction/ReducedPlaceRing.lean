import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ValueSumInverse
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueConstants
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueSurjective

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem reducedPlace_vl0 (hF : B.IsFunField κ F) (x : B.HPlace κ F) (g : F) (hg : x.1.valuation g < 1) :
    vl x g = 0 :=
  vl_eq_of_isFunField_of_valuation_lt_one hF x g 0 (by simpa using hg)

omit [IsAlgClosed κ] in
theorem reducedPlace_lt_of_not (x : B.HPlace κ F) (g : F) (hg : g ∉ x.1) : x.1.valuation g⁻¹ < 1 := by
  have : 1 < x.1.valuation g := by
    by_contra h
    push Not at h
    exact hg ((x.1.valuation_le_one_iff _).1 h)
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ this

def reducedPlaceSubring (hF : B.IsFunField κ F) (w : ValuationSubring κ) (x : B.HPlace κ F) :
    ValuationSubring L where
  carrier := {f | algebraMap L F f ∈ x.1 ∧ vl x (algebraMap L F f) ∈ w}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_mul]; exact x.1.mul_mem _ _ ha hb, ?_⟩
    rw [map_mul, vl_mul_of_isFunField hF x _ _ ha hb]
    exact w.mul_mem _ _ ha' hb'
  one_mem' := by
    refine ⟨by rw [map_one]; exact x.1.one_mem, ?_⟩
    rw [map_one, ← map_one (algebraMap κ F), ConstantResidueValue.placeValue_algebraMap₅]
    exact w.one_mem
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_add]; exact x.1.add_mem _ _ ha hb, ?_⟩
    rw [map_add, vl_add₂ hF x _ _ ha hb]
    exact w.add_mem _ _ ha' hb'
  zero_mem' := by
    refine ⟨by rw [map_zero]; exact x.1.zero_mem, ?_⟩
    rw [map_zero, ← map_zero (algebraMap κ F), ConstantResidueValue.placeValue_algebraMap₅]
    exact w.zero_mem
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by rw [map_neg]; exact x.1.neg_mem _ ha, ?_⟩
    rw [map_neg, vl_neg₂ hF x _ ha]
    exact w.neg_mem _ ha'
  mem_or_inv_mem' := by
    intro f
    by_cases h0 : f = 0
    · left
      refine ⟨by rw [h0, map_zero]; exact x.1.zero_mem, ?_⟩
      rw [h0, map_zero, ← map_zero (algebraMap κ F), ConstantResidueValue.placeValue_algebraMap₅]
      exact w.zero_mem
    by_cases h1 : algebraMap L F f ∈ x.1
    · by_cases h2 : algebraMap L F f⁻¹ ∈ x.1
      · have hm : vl x (algebraMap L F f) * vl x (algebraMap L F f⁻¹) = 1 := by
          rw [← vl_mul_of_isFunField hF x _ _ h1 h2, ← map_mul, mul_inv_cancel₀ h0, map_one,
            ← map_one (algebraMap κ F), ConstantResidueValue.placeValue_algebraMap₅]
        rcases w.mem_or_inv_mem (vl x (algebraMap L F f)) with h | h
        · exact Or.inl ⟨h1, h⟩
        · refine Or.inr ⟨h2, ?_⟩
          rw [eq_inv_of_mul_eq_one_right hm]
          exact h
      · left
        refine ⟨h1, ?_⟩
        have hlt := reducedPlace_lt_of_not x _ h2
        have hlt' : x.1.valuation (algebraMap L F f) < 1 := by simpa [map_inv₀] using hlt
        rw [reducedPlace_vl0 hF x _ hlt']
        exact w.zero_mem
    · right
      have hlt := reducedPlace_lt_of_not x _ h1
      rw [← map_inv₀] at hlt
      refine ⟨(x.1.valuation_le_one_iff _).1 hlt.le, ?_⟩
      rw [reducedPlace_vl0 hF x _ hlt]
      exact w.zero_mem

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
