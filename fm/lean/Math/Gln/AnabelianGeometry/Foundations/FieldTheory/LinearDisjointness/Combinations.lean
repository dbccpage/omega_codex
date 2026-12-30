import Mathlib

namespace PadicSections.G.LinearDisjointSpan

set_option linter.unusedSectionVars false

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem indep_of (F₀ : Set F)
    (h : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ F₀) → LinearIndependent K x → LinearIndependent Ω x)
    (s : Set F) (hs : s ⊆ F₀) (hK : LinearIndependent K (Subtype.val : s → F)) :
    LinearIndependent Ω (Subtype.val : s → F) := by
  rw [linearIndependent_iff']
  intro t g hg i hi
  let e := t.equivFin
  have hK' : LinearIndependent K (fun j : Fin t.card => ((e.symm j : t) : s).1) :=
    hK.comp _ (Subtype.val_injective.comp e.symm.injective)
  have hΩ := h t.card _ (fun j => hs ((e.symm j : t) : s).2) hK'
  rw [Fintype.linearIndependent_iff] at hΩ
  have hsum : ∑ j, g (e.symm j) • ((e.symm j : t) : s).1 = 0 := by
    rw [Equiv.sum_comp e.symm (fun x : t => g x • (x : s).1)]
    rw [Finset.sum_coe_sort t (fun x : s => g x • x.1)]
    exact hg
  have := hΩ _ hsum (e ⟨i, hi⟩)
  simpa using this

def IsSubfieldCombination (L : IntermediateField K Ω) (s : Set F) (y : F) : Prop :=
  ∃ c : s →₀ Ω, (∀ i, c i ∈ L) ∧ (c.sum fun i a => a • i.1) = y

variable (L : IntermediateField K Ω) (s : Set F)

theorem isSubfieldCombination_zero : IsSubfieldCombination L s 0 := ⟨0, fun _ => by simp, by simp⟩

theorem isSubfieldCombination_add {y z : F} (hy : IsSubfieldCombination L s y) (hz : IsSubfieldCombination L s z) : IsSubfieldCombination L s (y + z) := by
  obtain ⟨c, hc, rfl⟩ := hy
  obtain ⟨c', hc', rfl⟩ := hz
  refine ⟨c + c', fun i => by simpa using add_mem (hc i) (hc' i), ?_⟩
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]

theorem isSubfieldCombination_smul {γ : Ω} (hγ : γ ∈ L) {y : F} (hy : IsSubfieldCombination L s y) : IsSubfieldCombination L s (γ • y) := by
  obtain ⟨c, hc, rfl⟩ := hy
  refine ⟨γ • c, fun i => by simpa using mul_mem hγ (hc i), ?_⟩
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun i _ => smul_assoc γ (c i) (i : F)

theorem isSubfieldCombination_sum {ι : Type} (t : Finset ι) (f : ι → F) (h : ∀ i ∈ t, IsSubfieldCombination L s (f i)) :
    IsSubfieldCombination L s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isSubfieldCombination_zero L s
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isSubfieldCombination_add L s (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isSubfieldCombination_of_mem_span {f : F} (hf : f ∈ Submodule.span K s) : IsSubfieldCombination L s f := by
  have hr : f ∈ Submodule.span K (Set.range (Subtype.val : s → F)) := by
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hr
  refine ⟨c.mapRange (algebraMap K Ω) (map_zero _), fun i => ?_, ?_⟩
  · simp only [Finsupp.mapRange_apply]; exact IntermediateField.algebraMap_mem L (c i)
  · rw [Finsupp.sum_mapRange_index (h := fun (i : s) (a : Ω) => a • i.1) (fun _ => zero_smul Ω _)]
    simp only [algebraMap_smul]

theorem isSubfieldCombination_mul (hm : ∀ i j : s, IsSubfieldCombination L s (i.1 * j.1)) {y z : F} (hy : IsSubfieldCombination L s y)
    (hz : IsSubfieldCombination L s z) : IsSubfieldCombination L s (y * z) := by
  obtain ⟨c, hc, rfl⟩ := hy
  obtain ⟨c', hc', rfl⟩ := hz
  rw [Finsupp.sum_mul]
  refine isSubfieldCombination_sum L s _ _ fun i _ => ?_
  beta_reduce
  rw [Finsupp.mul_sum]
  refine isSubfieldCombination_sum L s _ _ fun j _ => ?_
  beta_reduce
  rw [smul_mul_smul_comm]
  exact isSubfieldCombination_smul L s (mul_mem (hc i) (hc' j)) (hm i j)

end PadicSections.G.LinearDisjointSpan
