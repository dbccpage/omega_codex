import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.RationalCoordinates

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem derOn_map_zero {R : Type} [Field R] {S : Subfield R} {D : R → R} (hD : DerOn S D) :
    D 0 = 0 := by
  have h := (hD 0 S.zero_mem 0 S.zero_mem).2.1
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem derivationOn_map_one {R : Type} [Field R] {S : Subfield R} {D : R → R} (hD : DerOn S D) :
    D 1 = 0 := by
  have h := (hD 1 S.one_mem 1 S.one_mem).2.2
  rw [mul_one, one_mul] at h
  have : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

theorem derivation_sum_algebraMap_mul (C : Cv K Ω) (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F)
    (hL : IsDerivationLiftToFunctions C L D δ) (h0 : ∀ f ∈ C.F₀, δ f = 0) {ι : Type} (S : Finset ι) (a : ι → Ω)
    (y : ι → C.F) (ha : ∀ i, a i ∈ L) (hy : ∀ i, y i ∈ C.F₀) :
    (∑ i ∈ S, algebraMap Ω C.F (a i) * y i) ∈ C.FunctionSubfieldOver L ∧
      δ (∑ i ∈ S, algebraMap Ω C.F (a i) * y i) = ∑ i ∈ S, algebraMap Ω C.F (D (a i)) * y i := by
  have hmemA : ∀ i, algebraMap Ω C.F (a i) ∈ C.FunctionSubfieldOver L := fun i =>
    Subfield.subset_closure (Or.inr ⟨a i, ha i, rfl⟩)
  have hmemY : ∀ i, y i ∈ C.FunctionSubfieldOver L := fun i => Subfield.subset_closure (Or.inl (hy i))
  have hterm : ∀ i, δ (algebraMap Ω C.F (a i) * y i) = algebraMap Ω C.F (D (a i)) * y i := by
    intro i
    rw [(hL.1 _ (hmemA i) _ (hmemY i)).2.2, h0 _ (hy i), mul_zero, zero_add, hL.2 _ (ha i),
      mul_comm]
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨(C.FunctionSubfieldOver L).zero_mem, by
      have h := (hL.1 0 (C.FunctionSubfieldOver L).zero_mem 0 (C.FunctionSubfieldOver L).zero_mem).2.1
      rw [add_zero] at h
      exact left_eq_add.1 h⟩
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hjm : algebraMap Ω C.F (a j) * y j ∈ C.FunctionSubfieldOver L := mul_mem (hmemA j) (hmemY j)
    refine ⟨add_mem hjm ih.1, ?_⟩
    rw [(hL.1 _ hjm _ ih.1).2.1, hterm j, ih.2]

theorem repr_derivation_eq (C : Cv K Ω) (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F)
    (hD : DerOn L.toSubfield D) (hL : IsDerivationLiftToFunctions C L D δ) (h0 : ∀ f ∈ C.F₀, δ f = 0)
    {s : Set C.F} (hs : s ⊆ (C.F₀ : Set C.F)) (hb : LinearIndependent Ω ((↑) : s → C.F))
    {x : C.F} (hx : x ∈ PadicSections.G.CoordinateSeparation.FbG hb L) :
    x ∈ C.FunctionSubfieldOver L ∧ ∃ h : δ x ∈ Submodule.span Ω (Set.range ((↑) : s → C.F)),
      ∀ i, hb.repr ⟨δ x, h⟩ i = D (hb.repr ⟨x, hx.1⟩ i) := by
  obtain ⟨hxs, hxL⟩ := hx
  set c := hb.repr ⟨x, hxs⟩ with hc
  have hsum : (Finsupp.linearCombination Ω ((↑) : s → C.F)) c = x := by
    have := hb.linearCombination_repr ⟨x, hxs⟩
    rw [← hc] at this; exact this
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
  have hsum2 : x = ∑ i ∈ c.support, algebraMap Ω C.F (c i) * (i : C.F) := by
    rw [← hsum]; exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  have hD0 : D 0 = 0 := derOn_map_zero hD
  obtain ⟨hxF, hδ⟩ := derivation_sum_algebraMap_mul C L D δ hL h0 c.support (fun i => c i) (fun i => (i : C.F))
    hxL (fun i => hs i.2)
  rw [← hsum2] at hxF hδ
  set c' : s →₀ Ω := c.mapRange D hD0 with hc'
  have hlc : (Finsupp.linearCombination Ω ((↑) : s → C.F)) c' = δ x := by
    rw [Finsupp.linearCombination_apply, hc', Finsupp.sum_mapRange_index (by simp), hδ,
      Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  have hmem : δ x ∈ Submodule.span Ω (Set.range ((↑) : s → C.F)) := by
    rw [← hlc]
    exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c', rfl⟩
  refine ⟨hxF, hmem, fun i => ?_⟩
  have hrep : hb.repr ⟨δ x, hmem⟩ = c' := hb.repr_eq hlc
  rw [hrep, hc', Finsupp.mapRange_apply]

end PadicSections.G.Mv
