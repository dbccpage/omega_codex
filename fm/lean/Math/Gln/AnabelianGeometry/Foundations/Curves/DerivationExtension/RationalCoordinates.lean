import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.LocalRingMain

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sum_projection_smul_eq_zero_fintype {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    (π : Ω →ₗ[L] L) {ι : Type} [Fintype ι] (a : ι → Ω) (x : ι → C.F)
    (hx : ∀ i, x i ∈ C.FunctionSubfieldOver L) (h0 : ∑ i, a i • x i = 0) :
    ∑ i, ((π (a i) : L) : Ω) • x i = 0 := by
  let e := Fintype.equivFin ι
  have h1 : ∑ j, a (e.symm j) • x (e.symm j) = 0 := by
    rw [← h0]; exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have h2 := hLD π _ (fun j => a (e.symm j)) (fun j => x (e.symm j)) (fun j => hx _) h1
  rw [← h2]; exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm

theorem coord_mem_of_mem_span {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    {s : Set C.F} (hs : s ⊆ (C.F₀ : Set C.F)) (hb : LinearIndependent Ω ((↑) : s → C.F))
    {x : C.F} (hxL : x ∈ C.FunctionSubfieldOver L) (hx : x ∈ Submodule.span Ω (Set.range ((↑) : s → C.F))) :
    x ∈ PadicSections.G.CoordinateSeparation.FbG hb L := by
  obtain ⟨π, hπ⟩ := Cv.exists_dual_apply_one_eq_one (K := K) L
  set c := hb.repr ⟨x, hx⟩ with hc
  have hsum : (Finsupp.linearCombination Ω ((↑) : s → C.F)) c = x := by
    have := hb.linearCombination_repr ⟨x, hx⟩
    rw [← hc] at this; exact this
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
  let ι := {i // i ∈ c.support}
  have hsum' : ∑ i : ι, c i.1 • ((i.1 : s) : C.F) = x := by
    rw [← hsum]; exact Finset.sum_coe_sort c.support (fun i => c i • (i : C.F))
  have hsL : ∀ i : s, (i : C.F) ∈ C.FunctionSubfieldOver L := fun i => Subfield.subset_closure (Or.inl (hs i.2))
  have h0 : ∑ j : Option ι, (Option.elim j (1 : Ω) fun i => -c i.1) •
      (Option.elim j x fun i => ((i.1 : s) : C.F)) = 0 := by
    rw [Fintype.sum_option]
    simp only [Option.elim, one_smul, neg_smul, Finset.sum_neg_distrib, hsum']
    exact add_neg_cancel x
  have h1 := sum_projection_smul_eq_zero_fintype C L hLD π _ _ (fun j => by cases j with
    | none => exact hxL
    | some i => exact hsL _) h0
  rw [Fintype.sum_option] at h1
  simp only [Option.elim, hπ, map_neg, IntermediateField.coe_neg, neg_smul, Finset.sum_neg_distrib] at h1
  rw [IntermediateField.coe_one, one_smul] at h1
  set c' : s →₀ Ω := c.mapRange (fun z => ((π z : L) : Ω)) (by simp) with hc'
  have hlc : (Finsupp.linearCombination Ω ((↑) : s → C.F)) c' = x := by
    rw [Finsupp.linearCombination_apply, hc', Finsupp.sum_mapRange_index (by simp)]
    rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
    linear_combination (exp := 1) -h1
  have hrep : hb.repr ⟨x, hx⟩ = c' := by
    apply hb.repr_eq
    exact hlc
  refine ⟨hx, fun i => ?_⟩
  rw [hrep, hc', Finsupp.mapRange_apply]
  exact (π (c i)).2

end PadicSections.G.Mv
