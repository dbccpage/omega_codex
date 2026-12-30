import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.SpanClosureRatio

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem span_mul {a b : C.F} (ha : a ∈ Submodule.span Ω (C.F₀ : Set C.F))
    (hb : b ∈ Submodule.span Ω (C.F₀ : Set C.F)) : a * b ∈ Submodule.span Ω (C.F₀ : Set C.F) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro x ⟨y, hy, z, hz, rfl⟩
  exact C.F₀.mul_mem hy hz

theorem closure_sub (y : C.F)
    (hy : y ∈ Subring.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' ((⊤ : IntermediateField K Ω) : Set Ω))) :
    y ∈ Submodule.span Ω (C.F₀ : Set C.F) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, -, rfl⟩
    · exact Submodule.subset_span hx
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span C.F₀.one_mem)
  | zero => exact Submodule.zero_mem _
  | one => exact Submodule.subset_span C.F₀.one_mem
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | neg x _ hx => exact Submodule.neg_mem _ hx
  | mul x y _ _ hx hy => exact span_mul C hx hy

theorem ratio (hFL : C.FunctionSubfieldOver ⊤ = ⊤) (f : C.F) : ∃ y ∈ Submodule.span Ω (C.F₀ : Set C.F),
    ∃ z ∈ Submodule.span Ω (C.F₀ : Set C.F), z ≠ 0 ∧ f = y / z := by
  have hf : f ∈ C.FunctionSubfieldOver ⊤ := hFL ▸ Subfield.mem_top f
  unfold Cv.FunctionSubfieldOver at hf
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hf
  by_cases hz0 : z = 0
  · refine ⟨0, Submodule.zero_mem _, 1, Submodule.subset_span C.F₀.one_mem, one_ne_zero, ?_⟩
    rw [← hyz, hz0, div_zero, zero_div]
  · exact ⟨y, closure_sub C y hy, z, closure_sub C z hz, hz0, hyz.symm⟩

theorem common (hli : ∀ (n : ℕ) (x : Fin n → C.F), (∀ i, x i ∈ C.F₀) → LinearIndependent K x →
      LinearIndependent Ω x) (y z : C.F) (hy : y ∈ Submodule.span Ω (C.F₀ : Set C.F))
    (hz : z ∈ Submodule.span Ω (C.F₀ : Set C.F)) :
    ∃ (n : ℕ) (e : Fin n → C.F) (a b : Fin n → Ω), (∀ i, e i ∈ C.F₀) ∧ LinearIndependent Ω e ∧
      y = ∑ i, a i • e i ∧ z = ∑ i, b i • e i := by
  obtain ⟨bs, hbS, hbspan, hbli⟩ := exists_linearIndependent K (C.F₀ : Set C.F)
  have hsub : Submodule.span Ω (C.F₀ : Set C.F) ≤ Submodule.span Ω bs := by
    refine Submodule.span_le.2 fun x hx => ?_
    have : x ∈ Submodule.span K bs := hbspan ▸ Submodule.subset_span hx
    exact Submodule.span_le_restrictScalars K Ω bs this
  obtain ⟨cy, hcy, hcyu⟩ := Submodule.mem_span_set.1 (hsub hy)
  obtain ⟨cz, hcz, hczu⟩ := Submodule.mem_span_set.1 (hsub hz)
  let T := cy.support ∪ cz.support
  let ι : Fin T.card ≃ T := T.equivFin.symm
  let e : Fin T.card → C.F := fun i => (ι i : C.F)
  have heb : ∀ i, e i ∈ bs := by
    intro i
    rcases Finset.mem_union.1 (ι i).2 with h | h
    · exact hcy h
    · exact hcz h
  have heinj : Function.Injective e := fun i j h => ι.injective (Subtype.ext h)
  have hKli : LinearIndependent K e :=
    hbli.comp (fun i => (⟨e i, heb i⟩ : bs)) fun i j h => heinj (Subtype.mk.inj h)
  refine ⟨T.card, e, fun i => cy (e i), fun i => cz (e i), fun i => hbS (heb i),
    hli _ e (fun i => hbS (heb i)) hKli, ?_, ?_⟩
  · rw [← hcyu, Finsupp.sum_of_support_subset cy Finset.subset_union_left (fun x r => r • x) (fun _ _ => zero_smul _ _),
      ← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp ι (fun x : T => cy x • (x : C.F))).symm
  · rw [← hczu, Finsupp.sum_of_support_subset cz Finset.subset_union_right (fun x r => r • x) (fun _ _ => zero_smul _ _),
      ← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp ι (fun x : T => cz x • (x : C.F))).symm

end PadicSections.G.SpanClosureRatio
