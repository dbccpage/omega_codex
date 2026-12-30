import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O

theorem traceOfLineQuotient_holds : TraceOfLineQuotient.{u} := by
  intro K W ι _ _ _ _ W0 S Wx d U hU0 hle hdim hsup hfin hd
  classical
  have hex : ∀ i : S, ∃ v ∈ Wx i, v ∉ W0 := by
    rintro ⟨i, hi⟩
    by_contra h
    push Not at h
    have h1 : Wx i ≤ W0 := fun v hv => h v hv
    have h2 := Submodule.finrank_mono h1
    have h3 := hdim i hi
    omega
  choose e he1 he2 using hex
  let b0 := Module.finBasis K W0
  let f : Fin (Module.finrank K W0) ⊕ S → W := Sum.elim (fun j => (b0 j : W)) e
  have hW0 : W0 ≤ Submodule.span K (Set.range f) := by
    intro w hw
    have hs := b0.sum_repr ⟨w, hw⟩
    have : w = ∑ j, b0.repr ⟨w, hw⟩ j • (b0 j : W) := by
      have := congrArg (fun x : W0 => (x : W)) hs
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [this]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
  have hWx : ∀ i : S, Wx i ≤ W0 ⊔ K ∙ e i := by
    intro i
    have h1 : W0 ⊔ K ∙ e i ≤ Wx i :=
      sup_le (hle i i.2) ((Submodule.span_singleton_le_iff_mem _ _).2 (he1 i))
    have h2 : W0 < W0 ⊔ K ∙ e i := by
      refine lt_of_le_of_ne le_sup_left fun h => he2 i ?_
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have h3 := Submodule.finrank_lt_finrank_of_lt h2
    exact (Submodule.eq_of_le_of_finrank_le h1 (by rw [hdim i i.2]; omega)).ge
  have hspan : ⊤ ≤ Submodule.span K (Set.range f) := by
    rw [← hsup]
    refine sup_le hW0 (iSup₂_le fun i hi => (hWx ⟨i, hi⟩).trans (sup_le hW0 ?_))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨Sum.inr ⟨i, hi⟩, rfl⟩)
  have hcard : Fintype.card (Fin (Module.finrank K W0) ⊕ S) = Module.finrank K W := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hfin]
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard
  let B := Module.Basis.mk hli hspan
  have hB : ∀ k, B k = f k := fun k => Module.Basis.mk_apply hli hspan k
  have hrep : ∀ w : W0, B.repr (w : W) = ∑ j, b0.repr w j • Finsupp.single (Sum.inl j) 1 := by
    intro w
    have hs := b0.sum_repr w
    have : (w : W) = ∑ j, b0.repr w j • B (Sum.inl j) := by
      have := congrArg (fun x : W0 => (x : W)) hs
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB]; rfl
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, B.repr_self]
  rw [LinearMap.trace_eq_matrix_trace K B, LinearMap.trace_eq_matrix_trace K b0]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have : U (B (Sum.inl j)) = ((U.restrict hU0 (b0 j) : W0) : W) := by rw [hB]; rfl
    rw [this, hrep]
    simp [Finsupp.single_apply]
  · rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hd i i.2 (e i) (he1 i)
    have : U (B (Sum.inr i)) = d i • B (Sum.inr i) + ((⟨_, h1⟩ : W0) : W) := by
      rw [hB]; simp [f]
    rw [this, map_add, map_smul, B.repr_self, hrep]
    simp [Finsupp.single_apply]

end O
end PadicSections
