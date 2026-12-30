import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.TowerMapDescent

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField
theorem faithfulSMul_of_field_algebra (G E : Type) [Field G] [Field E] [Algebra G E] : FaithfulSMul G E := inferInstance
section
variable {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {v : ι → Ω} (h : IsTranscendenceBasis F v)
include h
theorem exists_ringEquiv_extend_fixing_basis [IsAlgClosed Ω] (σ : F ≃+* F) : ∃ s : Ω ≃+* Ω, (∀ i, s (v i) = v i) ∧ ∀ c, s (algebraMap F Ω c) = algebraMap F Ω (σ c) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let a := h.1.aevalEquiv
  let e := (a.symm.toRingEquiv.trans (MvPolynomial.mapEquiv _ σ)).trans a.toRingEquiv
  have g : ∀ f, IsAlgClosure.equivOfEquiv Ω Ω e (MvPolynomial.aeval v f) = MvPolynomial.aeval v (MvPolynomial.map (σ : F →+* F) f) := fun f => by
    rw [← h.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← h.1.algebraMap_aevalEquiv]
    simp [e, a]
  exact ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun i => by simpa using g (.X i), fun c => by simpa using g (.C c)⟩
theorem isTranscendenceBasis_compl_algebraicClosure (A : Set ι) : IsTranscendenceBasis (algebraicClosure (adjoin F (v '' A)) Ω) fun i : ↥Aᶜ => v i := by
  have := faithfulSMul_of_field_algebra (adjoin F (v '' A)) (algebraicClosure (adjoin F (v '' A)) Ω)
  rw [← Algebra.IsAlgebraic.isTranscendenceBasis_iff (adjoin F (v '' A)), isTranscendenceBasis_adjoin_iff,
    (h.1.adjoin_of_disjoint (disjoint_compl_right (a := A))).isTranscendenceBasis_iff_isAlgebraic]
  have a := h.isAlgebraic
  rw [← Set.image_univ, ← Set.union_compl_self A, Set.image_union, Algebra.adjoin_union_eq_adjoin_adjoin, Set.image_eq_range v Aᶜ] at a
  exact a
theorem exists_finite_isAlgebraic_adjoin_image (C : Finset Ω) : ∃ A : Set ι, A.Finite ∧ ∀ z ∈ C, IsAlgebraic (adjoin F (v '' A)) z := by
  obtain ⟨I, hI, f, -, c⟩ := Matroid.exists_subset_finite_closure_of_subset_closure (M := AlgebraicIndependent.matroid F Ω) (Y := Set.range v) C.finite_toSet (by
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact fun z _ => h.isAlgebraic.1 z)
  refine ⟨v ⁻¹' I, f.preimage h.1.injective.injOn, fun z m => ?_⟩
  rw [Set.image_preimage_eq_of_subset hI, isAlgebraic_adjoin_iff]
  have := c m
  rwa [AlgebraicIndependent.matroid_closure_eq] at this
theorem exists_subfield_extend_ringAut_fix_basis [IsAlgClosed Ω] (C : Finset Ω) : ∃ (n : ℕ) (E : IntermediateField F Ω) (u : Fin n → E), IsAlgClosed E ∧ IsTranscendenceBasis F u ∧ (∀ z ∈ C, z ∈ E) ∧
    ∀ s₁ : RingAut E, (∀ l, s₁ (u l) = u l) → ∃ s : RingAut Ω, (∀ z : E, s z = s₁ z) ∧ ∀ i, s (v i) = v i := by
  obtain ⟨A, f, c⟩ := exists_finite_isAlgebraic_adjoin_image h C
  have := f.to_subtype
  let e := Finite.equivFin A
  let G := adjoin F (v '' A)
  let E := algebraicClosure G Ω
  let x : Fin (Nat.card A) → G := fun l => ⟨v (e.symm l), subset_adjoin _ _ ⟨_, (e.symm l).2, rfl⟩⟩
  have i : AlgebraicIndependent F x := AlgebraicIndependent.of_comp G.val ((h.1.comp ((↑) : A → ι) Subtype.val_injective).comp e.symm e.symm.injective)
  have b : IsTranscendenceBasis F x := by
    rw [i.isTranscendenceBasis_iff_isAlgebraic, ← isAlgebraic_adjoin_iff_top]
    have : adjoin F (Set.range x) = ⊤ := by
      apply map_injective G.val
      rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]
      refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
      · rintro ⟨l, rfl⟩; exact ⟨_, (e.symm l).2, rfl⟩
      · rintro ⟨j, m, rfl⟩; exact ⟨e ⟨j, m⟩, congrArg (fun y : A => v y) (e.symm_apply_apply ⟨j, m⟩)⟩
    exact ⟨fun z => isAlgebraic_algebraMap (⟨z, this ▸ mem_top⟩ : adjoin F (Set.range x))⟩
  have := faithfulSMul_of_field_algebra G E
  refine ⟨_, E.restrictScalars F, algebraMap G E ∘ x, IsAlgClosure.isAlgClosed G (K := E), b.algebraMap_comp (A := E), fun z m => (c z m).isIntegral, fun s₁ k => ?_⟩
  obtain ⟨s, s1, s2⟩ := exists_ringEquiv_extend_fixing_basis (isTranscendenceBasis_compl_algebraicClosure h A) s₁
  refine ⟨s, s2, fun j => ?_⟩
  by_cases m : j ∈ A
  · have := (s2 _).trans (congrArg _ (k (e ⟨j, m⟩)))
    have q : v (e.symm (e ⟨j, m⟩)) = v j := congrArg (fun y : A => v y) (e.symm_apply_apply ⟨j, m⟩)
    rw [← q]; exact this
  · exact s1 ⟨j, m⟩
theorem exists_ringEquiv_restrict_of_fixes_basis [IsAlgClosed Ω] {M : Type} [Field M] [Algebra Ω M] [Algebra F M] [IsScalarTower F Ω M] (s : RingAut M) (a : ∀ c, s (algebraMap F M c) = algebraMap F M c)
    (b : ∀ i, s (algebraMap Ω M (v i)) = algebraMap Ω M (v i)) : ∃ σ : Ω ≃+* Ω, ∀ z, s (algebraMap Ω M z) = algebraMap Ω M (σ z) := by
  let R := Algebra.adjoin F (Set.range v)
  have r : ∀ z : M, z ∈ Set.range (algebraMap Ω M) ↔ IsAlgebraic R z := fun z => ⟨by rintro ⟨y, rfl⟩; exact (h.isAlgebraic.1 y).algebraMap, fun q => by
    have := (q.extendScalars (S := Ω) Subtype.val_injective).isIntegral
    exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible this))⟩
  let g : M ≃ₐ[R] M := AlgEquiv.ofRingEquiv (f := s) fun ⟨y, m⟩ => by
    show s (algebraMap Ω M y) = algebraMap Ω M y
    induction m using Algebra.adjoin_induction with
    | mem _ m => obtain ⟨i, rfl⟩ := m; exact b i
    | algebraMap c => rw [← IsScalarTower.algebraMap_apply, a]
    | add _ _ _ _ p q => rw [map_add, map_add, p, q]
    | mul _ _ _ _ p q => rw [map_mul, map_mul, p, q]
  obtain ⟨σ, e⟩ := th_res s (algebraMap Ω M) fun z => by
    rw [r, r]; exact isAlgebraic_algHom_iff g.toAlgHom g.injective
  exact ⟨σ, fun z => (e z).symm⟩
end
theorem pointLifting_D1 : D1 := by
  intro K L Ω _ _ _ _ _ _ _ _ _ t C ht Ω₀ e
  obtain ⟨w, hw⟩ := exists_isTranscendenceBasis K L
  have b := isTranscendenceBasis_compl_algebraicClosure (hw.sumElim_comp ht) (Set.range Sum.inl)
  rw [← Set.range_comp, Sum.elim_comp_inl, Subtype.range_coe, ← e] at b
  obtain ⟨n, E, u, c, hu, hC, k⟩ := exists_subfield_extend_ringAut_fix_basis b C
  refine ⟨n, E, u, c, hu, hC, fun s₁ p q => ?_⟩
  obtain ⟨s, s1, s2⟩ := k s₁ p
  obtain ⟨σ, r⟩ := exists_ringEquiv_restrict_of_fixes_basis hw s (fun a => by
    have m : algebraMap K Ω a ∈ E := E.algebraMap_mem (algebraMap (adjoin K t) Ω₀ (algebraMap K _ a))
    exact (s1 ⟨_, m⟩).trans (congrArg Subtype.val (q ⟨_, m⟩ ((adjoin K t).algebraMap_mem a)))) fun i => s2 ⟨.inr i, by simp⟩
  exact ⟨s, σ, s1, r⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
