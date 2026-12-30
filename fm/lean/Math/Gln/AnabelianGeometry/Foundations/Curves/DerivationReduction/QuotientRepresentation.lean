import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.FiniteSumRepresentation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem isFiniteCombination_of_mem_closure {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (E L' : IntermediateField K Ω) {y : C.F}
    (hy : y ∈ Subring.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (E : Set Ω))) :
    IsFiniteCombination C E L' y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨e, he, rfl⟩
    · simpa using isFiniteCombination_smul_single C E L' (E.one_mem) (mem_functionsOver_of_mem_baseFunctions C L' hx)
    · have := isFiniteCombination_smul_single C E L' he (Subfield.one_mem (C.FunctionSubfieldOver L'))
      simpa [Algebra.smul_def] using this
  | zero => exact isFiniteCombination_zero C E L'
  | one => simpa using isFiniteCombination_smul_single C E L' (E.one_mem) (Subfield.one_mem (C.FunctionSubfieldOver L'))
  | add x y _ _ hx hy => exact isFiniteCombination_add C E L' hx hy
  | neg x _ hx => exact isFiniteCombination_neg C E L' hx
  | mul x y _ _ hx hy => exact isFiniteCombination_mul C E L' hx hy

theorem exists_isFiniteCombination_eq_div {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (E L' : IntermediateField K Ω) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver E) :
    ∃ N M : C.F, IsFiniteCombination C E L' N ∧ IsFiniteCombination C E L' M ∧ M ≠ 0 ∧ f = N / M := by
  obtain ⟨y, hy, z, hz, rfl⟩ := (Subfield.mem_closure_iff).1 hf
  by_cases h0 : z = 0
  · refine ⟨0, 1, isFiniteCombination_zero C E L', ?_, one_ne_zero, by simp [h0]⟩
    simpa using isFiniteCombination_smul_single C E L' (E.one_mem) (Subfield.one_mem (C.FunctionSubfieldOver L'))
  · exact ⟨y, z, isFiniteCombination_of_mem_closure C E L' hy, isFiniteCombination_of_mem_closure C E L' hz, h0, rfl⟩

end PadicSections.G.Mv
