import Mathlib

noncomputable section

namespace PadicSections.G.TranscendenceDegreeOfClosure

open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem alg_mono {E E' : IntermediateField K Ω} (h : E ≤ E') {y : Ω} (hy : IsAlgebraic E y) :
    IsAlgebraic E' y := by
  let _ : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hy.extendScalars (IntermediateField.inclusion h).injective

theorem alg_of_basis (X : IntermediateField K Ω) {ι : Type} (x : ι → X)
    (hx : IsTranscendenceBasis K x) :
    ∀ y ∈ X, IsAlgebraic (adjoin K (Set.range (fun i => (x i : Ω)))) y := by
  intro y hy
  have hv : AlgebraicIndependent K (fun i => (x i : Ω)) := hx.1.map' (f := X.val) X.val.injective
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hna
  have h1 : AlgebraicIndependent K (fun o : Option ι => o.elim y (fun i => (x i : Ω))) :=
    (hv.option_iff_transcendental y).2 hna
  have h2 : AlgebraicIndependent K (fun o : Option ι => o.elim (⟨y, hy⟩ : X) x) := by
    have he : (X.val : X →ₐ[K] Ω) ∘ (fun o : Option ι => o.elim (⟨y, hy⟩ : X) x) =
        fun o => o.elim y (fun i => (x i : Ω)) := by
      funext o; cases o <;> rfl
    rw [← AlgHom.algebraicIndependent_iff X.val X.val.injective, he]
    exact h1
  have h3 := (hx.1.option_iff_transcendental (⟨y, hy⟩ : X)).1 h2
  exact h3 (hx.isAlgebraic.isAlgebraic _)

theorem fin_basis (X : IntermediateField K Ω) (hX : Algebra.trdeg K X < Cardinal.aleph0) :
    ∃ s : Set Ω, s.Finite ∧ s ⊆ X ∧ ∀ y ∈ X, IsAlgebraic (adjoin K s) y := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K X
  have hfin : t.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (ht.cardinalMk_eq_trdeg.trans_lt hX)
  have : Finite t := hfin.to_subtype
  refine ⟨Set.range (fun i : t => ((i : X) : Ω)), Set.finite_range _, ?_, alg_of_basis X _ ht⟩
  rintro _ ⟨i, rfl⟩
  exact (i : X).2

theorem trdeg_cl (s : Set Ω) (hs : s.Finite) :
    Algebra.trdeg K ((algebraicClosure (adjoin K s) Ω).restrictScalars K) < Cardinal.aleph0 := by
  have hF : Algebra.trdeg K (adjoin K s) < Cardinal.aleph0 := by
    have : Algebra.EssFiniteType K (adjoin K s) :=
      (IntermediateField.essFiniteType_iff).2 (fg_adjoin_of_finite hs)
    exact trdeg_lt_aleph0 K (adjoin K s)
  let e : ((algebraicClosure (adjoin K s) Ω).restrictScalars K) ≃ₐ[K]
      (algebraicClosure (adjoin K s) Ω) :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have : FaithfulSMul (adjoin K s) (algebraicClosure (adjoin K s) Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (adjoin K s) (algebraicClosure (adjoin K s) Ω)).injective
  have h0 : Algebra.trdeg (adjoin K s) (algebraicClosure (adjoin K s) Ω) = 0 :=
    trdeg_eq_zero_iff.2 inferInstance
  rw [e.trdeg_eq, ← trdeg_add_eq K (adjoin K s), h0, add_zero]
  exact hF

theorem part_c [IsAlgClosed Ω] (L L' : IntermediateField K Ω)
    (hL : Algebra.trdeg K L < Cardinal.aleph0) (hL' : Algebra.trdeg K L' < Cardinal.aleph0) :
    ∃ L'' : IntermediateField K Ω, (IsAlgClosed L'' ∧ Algebra.trdeg K L'' < Cardinal.aleph0) ∧
      L ⊔ L' ≤ L'' ∧ ∀ a ∈ L'', IsAlgebraic ↥(L ⊔ L') a := by
  obtain ⟨s, hs, hsL, has⟩ := fin_basis L hL
  obtain ⟨s', hs', hsL', has'⟩ := fin_basis L' hL'
  let F := adjoin K (s ∪ s')
  let Y := algebraicClosure F Ω
  have hFM : F ≤ L ⊔ L' := adjoin_le_iff.2 (Set.union_subset
    (fun x hx => (le_sup_left : L ≤ L ⊔ L') (hsL hx))
    (fun x hx => (le_sup_right : L' ≤ L ⊔ L') (hsL' hx)))
  have hY : IsAlgClosed Y := IsAlgClosure.isAlgClosed F
  let e : (Y.restrictScalars K) ≃+* Y :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  refine ⟨Y.restrictScalars K, ⟨IsAlgClosed.of_ringEquiv _ _ e.symm, trdeg_cl _ (hs.union hs')⟩,
    sup_le ?_ ?_, ?_⟩
  · intro y hy
    rw [mem_restrictScalars, mem_algebraicClosure_iff]
    exact alg_mono (adjoin.mono K _ _ Set.subset_union_left) (has y hy)
  · intro y hy
    rw [mem_restrictScalars, mem_algebraicClosure_iff]
    exact alg_mono (adjoin.mono K _ _ Set.subset_union_right) (has' y hy)
  · intro a ha
    rw [mem_restrictScalars, mem_algebraicClosure_iff] at ha
    exact alg_mono hFM ha

end PadicSections.G.TranscendenceDegreeOfClosure
