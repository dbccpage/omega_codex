import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Statement02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsFiniteCombination {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (E L' : IntermediateField K Ω) (y : C.F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Ω) (x : ι → C.F), (∀ i, a i ∈ E) ∧
    (∀ i, x i ∈ C.FunctionSubfieldOver L') ∧ y = ∑ i, a i • x i

theorem FL_monotone_of_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L₁ L₂ : IntermediateField K Ω} (h : L₁ ≤ L₂) : C.FunctionSubfieldOver L₁ ≤ C.FunctionSubfieldOver L₂ :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem algebraMap_mem_functionsOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) {a : Ω} (ha : a ∈ L) : algebraMap Ω C.F a ∈ C.FunctionSubfieldOver L :=
  Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)

theorem mem_functionsOver_of_mem_baseFunctions {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) {x : C.F} (hx : x ∈ C.F₀) : x ∈ C.FunctionSubfieldOver L :=
  Subfield.subset_closure (Or.inl hx)

theorem isFiniteCombination_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (E L' : IntermediateField K Ω) : IsFiniteCombination C E L' 0 :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun i => i.elim, fun i => i.elim, by simp⟩

theorem isFiniteCombination_smul_single {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (E L' : IntermediateField K Ω) {a : Ω} {x : C.F} (ha : a ∈ E) (hx : x ∈ C.FunctionSubfieldOver L') :
    IsFiniteCombination C E L' (a • x) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => x, fun _ => ha, fun _ => hx, by simp⟩

theorem isFiniteCombination_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (E L' : IntermediateField K Ω) {y z : C.F} (hy : IsFiniteCombination C E L' y)
    (hz : IsFiniteCombination C E L' z) : IsFiniteCombination C E L' (y + z) := by
  obtain ⟨ι, _, a, x, ha, hx, rfl⟩ := hy
  obtain ⟨ι', _, a', x', ha', hx', rfl⟩ := hz
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim a a', Sum.elim x x', ?_, ?_, ?_⟩
  · rintro (i | i) <;> simp [ha, ha']
  · rintro (i | i) <;> simp [hx, hx']
  · rw [Fintype.sum_sum_type]; simp

theorem isFiniteCombination_neg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (E L' : IntermediateField K Ω) {y : C.F} (hy : IsFiniteCombination C E L' y) :
    IsFiniteCombination C E L' (-y) := by
  obtain ⟨ι, _, a, x, ha, hx, rfl⟩ := hy
  refine ⟨ι, inferInstance, fun i => -a i, x, fun i => E.neg_mem (ha i), hx, ?_⟩
  simp [Finset.sum_neg_distrib]

theorem isFiniteCombination_mul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (E L' : IntermediateField K Ω) {y z : C.F} (hy : IsFiniteCombination C E L' y)
    (hz : IsFiniteCombination C E L' z) : IsFiniteCombination C E L' (y * z) := by
  obtain ⟨ι, _, a, x, ha, hx, rfl⟩ := hy
  obtain ⟨ι', _, a', x', ha', hx', rfl⟩ := hz
  refine ⟨ι × ι', inferInstance, fun q => a q.1 * a' q.2, fun q => x q.1 * x' q.2,
    fun q => E.mul_mem (ha q.1) (ha' q.2), fun q => Subfield.mul_mem _ (hx q.1) (hx' q.2), ?_⟩
  rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact smul_mul_smul_comm (a i) (x i) (a' j) (x' j)

end PadicSections.G.Mv
