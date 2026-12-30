import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Formula
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem functions_over_subfield_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem value_mem_sup_pointField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (k₀ L L' : IntermediateField K Ω) (V : C.CurvePlace₂)
    (hV : C.IsGenericPointOver L' V) (hLL : L ≤ L') {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) :
    C.vl V f ∈ L ⊔ C.ptF k₀ V := by
  have hreg : ∀ g ∈ C.FunctionSubfieldOver L, g ∈ V.1 := fun g hg =>
    PadicSections.G.CartierSumValues.reg C hV (functions_over_subfield_mono C hLL hg)
  have hf' : f ∈ Subfield.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (L : Set Ω)) := hf
  induction hf' using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, ha, rfl⟩
    · have hxk : x ∈ C.FunctionSubfieldOver k₀ := Subfield.subset_closure (Or.inl hx)
      have hxL : x ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl hx)
      exact (le_sup_right : C.ptF k₀ V ≤ _) (placeValue_mem_ptF C k₀ V x hxk (hreg x hxL))
    · rw [C.placeValue_algebraMap₂ hF hΩ V a]
      exact (le_sup_left : L ≤ _) ha
  | one =>
    rw [C.placeValue_one_eq_one hF hΩ V]
    exact one_mem _
  | add x y hx hy ihx ihy =>
    rw [C.placeValue_add₂ hF hΩ V (hreg x hx) (hreg y hy)]
    exact add_mem (ihx hx) (ihy hy)
  | neg x hx ih =>
    rw [C.placeValue_neg₂ hF hΩ V (hreg x hx)]
    exact neg_mem (ih hx)
  | inv x hx ih =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero, C.placeValue_zero hF hΩ V]
      exact zero_mem _
    · rw [(C.inv_mem_and_placeValue_inv_of_ne_zero hF hΩ V (hreg x hx)
        (PadicSections.G.CartierSumValues.value_ne_zero_of_generic₂ C hF hΩ hV (functions_over_subfield_mono C hLL hx) h0)).2]
      exact inv_mem (ih hx)
  | mul x y hx hy ihx ihy =>
    rw [C.placeValue_mul₃ hF hΩ V (hreg x hx) (hreg y hy)]
    exact mul_mem (ihx hx) (ihy hy)

end PadicSections.G
