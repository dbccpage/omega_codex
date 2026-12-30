import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.AdjoinFiniteTranscendenceDegree

theorem gen_basis {F E : Type} [Field F] [Field E] [Algebra F E] (S : Set E) (h : ℕ)
    (hS : Algebra.trdeg F (IntermediateField.adjoin F S) = h) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → E), AlgebraicIndependent F y ∧ Fintype.card ι = h ∧
      ∀ i, y i ∈ IntermediateField.adjoin F S := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F (IntermediateField.adjoin F S)
  have hc := hs.cardinalMk_eq_trdeg
  rw [hS] at hc
  have hfin : Finite s := Cardinal.mk_lt_aleph0_iff.1 (hc ▸ (Cardinal.natCast_lt_aleph0 (n := h)))
  have : Fintype s := Fintype.ofFinite _
  refine ⟨s, this, fun i => ((i : IntermediateField.adjoin F S) : E), ?_, ?_, fun i => (i : IntermediateField.adjoin F S).2⟩
  · exact hs.1.map' (f := (IntermediateField.adjoin F S).val) Subtype.val_injective
  · rw [Cardinal.mk_fintype] at hc
    exact_mod_cast hc

theorem alg_transfer {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (E1 k0' : IntermediateField K Ω)
    (S : Set Ω) (hle : E1 ≤ (IntermediateField.adjoin k0' S).restrictScalars K) (a : Ω)
    (ha : IsAlgebraic E1 a) : IsAlgebraic (Algebra.adjoin k0' S) a := by
  let f : E1 →+* IntermediateField.adjoin k0' S :=
    { toFun := fun x => ⟨x, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    have := congrArg (fun z : IntermediateField.adjoin k0' S => (z : Ω)) hxy
    exact Subtype.ext this
  have h1 := ha.ringHom_of_comp_eq f (RingHom.id Ω) hf (by ext x; rfl)
  exact IntermediateField.isAlgebraic_adjoin_iff.1 h1

theorem sup_le_adjoin {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (k0' : IntermediateField K Ω)
    (S : Set Ω) : k0' ⊔ IntermediateField.adjoin K S ≤ (IntermediateField.adjoin k0' S).restrictScalars K := by
  apply sup_le
  · intro x hx
    exact (IntermediateField.adjoin k0' S).algebraMap_mem ⟨x, hx⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact IntermediateField.subset_adjoin k0' S hx

theorem trdeg_adjoin_finite {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ} (r : Fin N → Ω) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range r)) < Cardinal.aleph0 := by
  have : Algebra.EssFiniteType K (IntermediateField.adjoin K (Set.range r)) :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.finite_range r))
  exact finTrdeg_iff_trdeg.1 inferInstance

end PadicSections.G.AdjoinFiniteTranscendenceDegree
