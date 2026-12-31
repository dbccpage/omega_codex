import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck
open IntermediateField Cardinal
open AbsoluteGrothendieck.L0 (Qb)
theorem emb_ext {R E C : Type} [CommRing R] [IsDomain R] [Field E] [Field C] [IsAlgClosed C] [Algebra R E] [Algebra.IsAlgebraic R E]
    (h : Function.Injective (algebraMap R E)) (f : R →+* C) (hf : Function.Injective f) : ∃ φ : E →+* C, ∀ x, φ (algebraMap R E x) = f x := by
  let := f.toAlgebra
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective _ _).2 hf
  exact ⟨(IsAlgClosed.lift : E →ₐ[R] C), (IsAlgClosed.lift : E →ₐ[R] C).commutes⟩
theorem emb_card (B E C : Type) [Field B] [Field E] [Field C] [IsAlgClosed C] [Algebra B E] [Algebra B C]
    (hB : #B ≤ ℵ₀) (hC : ℵ₀ < #C) (hE : #E ≤ #C) : ∃ φ : E →+* C, ∀ x, φ (algebraMap B E x) = algebraMap B C x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis B C
  obtain ⟨j⟩ : Nonempty (s ↪ t) := by
    rw [← Cardinal.le_def, ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hB hC]
    exact (Cardinal.mk_set_le s).trans hE
  have hu := ht.1.comp j j.injective
  have := hs.isAlgebraic
  let f := (MvPolynomial.aeval (R := B) (((↑) : t → C) ∘ j)).comp hs.1.aevalEquiv.symm.toAlgHom
  obtain ⟨φ, hφ⟩ := emb_ext (E := E) Subtype.val_injective f.toRingHom fun x y e => hs.1.aevalEquiv.symm.injective (hu e)
  exact ⟨φ, fun x => (hφ (algebraMap B _ x)).trans (f.commutes x)⟩
theorem emb : CurvesBelowTowersStatements.AllConstantsEmbedInPadicClosure := by
  intro p _ k _ _ _ K _ _ _ ⟨F, _, _, ⟨s, hs⟩, ⟨j⟩⟩
  have h1 : #ℚ_[p] ≤ #(Qb p) := Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (Qb p)).injective
  have h0 : ℵ₀ < #(Qb p) := Cardinal.aleph0_lt_continuum.trans_le ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans h1)
  have h2 : (#(s : Set F)) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  constructor
  · have h3 := cardinalMk_adjoin_le ℚ_[p] (s : Set F)
    rw [hs, topEquiv.toEquiv.cardinal_eq] at h3
    obtain ⟨φ, -⟩ := emb_card ℚ k (Qb p) Cardinal.mk_le_aleph0 h0 ((Algebra.IsAlgebraic.cardinalMk_le_max K k).trans
      (max_le ((Cardinal.mk_le_of_injective j.injective).trans (h3.trans (max_le (max_le h1 (h2.trans h0.le)) h0.le))) h0.le))
    exact ⟨φ⟩
  intro hK
  have h4 : ∀ z ∈ adjoin ℚ_[p] (s : Set F), ∃ P : Set ℚ_[p], P.Countable ∧ ∀ B : Subfield ℚ_[p], P ⊆ B → z ∈ adjoin B (s : Set F) := by
    intro z hz
    induction hz using adjoin_induction with
    | mem x hx => exact ⟨∅, Set.countable_empty, fun B _ => subset_adjoin _ _ hx⟩
    | algebraMap x => exact ⟨{x}, Set.countable_singleton x, fun B h => _root_.algebraMap_mem _ (⟨x, h rfl⟩ : B)⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP, hx⟩ := hx
      obtain ⟨P', hP', hy⟩ := hy
      exact ⟨P ∪ P', hP.union hP', fun B h => add_mem (hx B (Set.subset_union_left.trans h)) (hy B (Set.subset_union_right.trans h))⟩
    | inv x _ hx =>
      obtain ⟨P, hP, hx⟩ := hx
      exact ⟨P, hP, fun B h => inv_mem (hx B h)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, hP, hx⟩ := hx
      obtain ⟨P', hP', hy⟩ := hy
      exact ⟨P ∪ P', hP.union hP', fun B h => mul_mem (hx B (Set.subset_union_left.trans h)) (hy B (Set.subset_union_right.trans h))⟩
  choose P hP hz using fun c : K => h4 (j c) (hs ▸ mem_top)
  let B := Subfield.closure (⋃ c, P c)
  have hB : #B ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 (Set.countable_iUnion hP)) le_rfl)
  obtain ⟨φ, hφ⟩ := emb_card B (adjoin B (s : Set F)) (Qb p) hB h0
    ((cardinalMk_adjoin_le B (s : Set F)).trans ((max_le (max_le hB h2) le_rfl).trans h0.le))
  let j' : K →+* adjoin B (s : Set F) := j.codRestrict _ fun c => hz c B ((Set.subset_iUnion P c).trans Subfield.subset_closure)
  obtain ⟨ι, hι⟩ := emb_ext (E := k) (algebraMap K k).injective (φ.comp j') (φ.comp j').injective
  let N := adjoin ℚ_[p] (Set.range fun x : s => φ ⟨x, subset_adjoin _ _ x.2⟩)
  have : FiniteDimensional ℚ_[p] N := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h5 : ∀ z (hz : z ∈ adjoin B (s : Set F)), φ ⟨z, hz⟩ ∈ N := by
    intro z hz
    induction hz using adjoin_induction with
    | mem x hx => exact subset_adjoin _ _ ⟨⟨x, hx⟩, rfl⟩
    | algebraMap x => exact (hφ x).symm ▸ _root_.algebraMap_mem N x.1
    | add x y hx hy h h' => exact (map_add φ ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem h h'
    | inv x hx h => exact (map_inv₀ φ ⟨x, hx⟩).symm ▸ inv_mem h
    | mul x y hx hy h h' => exact (map_mul φ ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem h h'
  refine ⟨ι, Submodule.finiteDimensional_of_le (S₁ := (adjoin ℚ_[p] _).toSubmodule) (S₂ := N.toSubmodule) (adjoin_le_iff.2 ?_)⟩
  rintro _ ⟨c, rfl⟩
  simp only [hι]
  exact h5 _ _
end ProPGrothendieck
