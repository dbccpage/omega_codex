import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical

namespace PadicSections.G.SumMembershipDescent

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem sum_mem (C : Cv K Ω) (L : IntermediateField K Ω) (δ : C.F → C.F) (hδ : DerOn (C.FunctionSubfieldOver L) δ)
    (U : Submodule Ω C.F) {n : ℕ} (g : Fin n → C.F) (hg : ∀ i, g i ∈ C.FunctionSubfieldOver L) (hgU : ∀ i, δ (g i) ∈ U) :
    ∀ s : Finset (Fin n), (∑ i ∈ s, g i) ∈ C.FunctionSubfieldOver L ∧ δ (∑ i ∈ s, g i) ∈ U := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨zero_mem _, ?_⟩
    have h := (hδ 0 (zero_mem _) 0 (zero_mem _)).2.1
    rw [add_zero] at h
    have : δ 0 = 0 := by
      have := congrArg (fun x => x - δ 0) h
      simpa using this.symm
    rw [this]; exact zero_mem _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ⟨add_mem (hg a) ih.1, ?_⟩
    rw [(hδ _ (hg a) _ ih.1).2.1]
    exact add_mem (hgU a) ih.2

theorem desc (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω)
    (D : Ω → Ω) (δ : C.F → C.F) (hL : IsDerivationLiftToFunctions C L D δ) (U : Submodule Ω C.F) (S : Set C.F)
    (hS : S ⊆ C.FunctionSubfieldOver L) (hSU : S ⊆ U) (hδS : ∀ y ∈ S, δ y ∈ U) :
    ∀ f ∈ Submodule.span Ω S, f ∈ C.FunctionSubfieldOver L → δ f ∈ U := by
  intro f hf hfL
  obtain ⟨n, c, y, hsum⟩ := Submodule.mem_span_set'.1 hf
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
    (by rw [LinearMap.ker_eq_bot]; exact (algebraMap L Ω).injective)
  have hπ1 : π 1 = 1 := by
    have := congrArg (fun φ => φ 1) hπ
    simpa using this
  have hx : ∀ i, (Fin.cons f (fun i => (y i : C.F)) : Fin (n + 1) → C.F) i ∈ C.FunctionSubfieldOver L := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact hfL
    · exact hS (y j).2
  have h0 : ∑ i, (Fin.cons (-1) c : Fin (n + 1) → Ω) i •
      (Fin.cons f (fun i => (y i : C.F)) : Fin (n + 1) → C.F) i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hsum, neg_add_cancel]
  have h1 := placeDivisorFirstStatement_holds p K k Ω hp hU C hC L π (n + 1) _ _ hx h0
  rw [Fin.sum_univ_succ] at h1
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, hπ1] at h1
  have hfe : f = ∑ i, ((π (c i) : L) : Ω) • (y i : C.F) := by
    have := congrArg (fun x => x + f) h1
    simp only [IntermediateField.coe_neg, IntermediateField.coe_one, neg_smul, one_smul,
      zero_add] at this
    rw [← this]; abel
  rw [hfe]
  have hmemA : ∀ i, algebraMap Ω C.F ((π (c i) : L) : Ω) ∈ C.FunctionSubfieldOver L := fun i =>
    Subfield.subset_closure (Or.inr ⟨_, (π (c i)).2, rfl⟩)
  refine (sum_mem C L δ hL.1 U (fun i => ((π (c i) : L) : Ω) • (y i : C.F)) (fun i => ?_)
    (fun i => ?_) Finset.univ).2
  · rw [Algebra.smul_def]; exact mul_mem (hmemA i) (hS (y i).2)
  · rw [Algebra.smul_def, (hL.1 _ (hmemA i) _ (hS (y i).2)).2.2, hL.2 _ (π (c i)).2]
    refine add_mem ?_ ?_
    · rw [← Algebra.smul_def]; exact U.smul_mem _ (hδS _ (y i).2)
    · rw [mul_comm, ← Algebra.smul_def]; exact U.smul_mem _ (hSU (y i).2)

end PadicSections.G.SumMembershipDescent
