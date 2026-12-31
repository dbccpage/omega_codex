import Gln.ForMathlib.Compatibility02.Lemmas

open Cardinal Set

variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]

variable (R) in
theorem exists_algebraicIndependent_restrict [IsDomain A] [FaithfulSMul R A] (x : ι → A) :
    ∃ T : Set ι, AlgebraicIndependent R (fun i : T ↦ x i) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin R (range fun i : T ↦ x i)) (x i) := by
  obtain ⟨t, basis⟩ := (AlgebraicIndependent.matroid R A).exists_isBasis (range x) (subset_univ _)
  obtain ⟨independent, subset, algebraic⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 basis
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  rw [forall_mem_range, image_eq_range] at algebraic
  exact ⟨T, (algebraicIndependent_image injOn).2 independent, algebraic⟩

namespace AlgebraicIndependent

variable [IsDomain A] {x : ι → A}

theorem exists_comp_of_isAlgebraic (hx : AlgebraicIndependent R x) {w : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range w)) (x i)) :
    ∃ f : ι → κ, AlgebraicIndependent R (w ∘ f) := by
  have := (faithfulSMul_iff_algebraMap_injective R A).2 hx.algebraMap_injective
  have := (algebraMap R A).domain_nontrivial
  let M := matroid R A
  obtain ⟨t, ht⟩ := M.exists_isBasis (range w) (subset_univ _)
  have indep : M.Indep (range x) := hx.to_subtype_range
  have spanned : range x ⊆ M.closure (range w) := by
    rw [matroid_closure_eq]
    exact range_subset_iff.2 alg
  obtain ⟨e⟩ : Nonempty (range x ↪ t) :=
    indep.cardinalMk_le_isBasis ht.isBasis_closure_right spanned
  let g : ι ↪ t := (Equiv.ofInjective x hx.injective).toEmbedding.trans e
  choose f hf using fun i ↦ ht.subset (g i).2
  exact ⟨f, by simpa [Function.comp_def, hf] using AlgebraicIndependent.comp ht.indep g g.injective⟩

theorem of_isAlgebraic_of_card_le [Finite κ] (hx : AlgebraicIndependent R x) {y : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range y)) (x i)) (card : Nat.card κ ≤ Nat.card ι) :
    AlgebraicIndependent R y := by
  have := (algebraMap R A).domain_nontrivial
  obtain ⟨f, hf⟩ := hx.exists_comp_of_isAlgebraic alg
  have bijective : f.Bijective := hf.injective.of_comp.bijective_of_nat_card_le card
  exact (algebraicIndependent_equiv (.ofBijective f bijective)).1 hf

end AlgebraicIndependent

theorem Transcendental.algebraicIndependent_of_aeval_eq {k W L : Type*} [Field k] [Field W]
    [Field L] [Algebra k W] [Algebra k L] [Algebra W L] [IsScalarTower k W L] {r : W}
    (hr : Transcendental k r) {f : MvPolynomial (Fin 2) k} {z : Fin 2 → L}
    (eq : f.aeval z = algebraMap W L r) {l : Fin 2} (hz : Transcendental W (z l)) :
    AlgebraicIndependent k z := by
  have independent : AlgebraicIndependent k (Sum.elim ![z l] (algebraMap W L ∘ ![r])) :=
    .sumElim_comp (algebraicIndependent_unique_type_iff.2 hr)
      (algebraicIndependent_unique_type_iff.2 hz)
  let A := Algebra.adjoin k (range z)
  have algebraic (P : MvPolynomial (Fin 2) k) : IsAlgebraic A (P.aeval z) :=
    isAlgebraic_algebraMap (⟨_, (Algebra.adjoin_range_eq_range_aeval k z).ge ⟨P, rfl⟩⟩ : A)
  have both : IsAlgebraic A (z l) ∧ IsAlgebraic A (algebraMap W L r) :=
    ⟨by simpa using algebraic (.X l), eq ▸ algebraic f⟩
  exact independent.of_isAlgebraic_of_card_le (by simpa using both) (by simp)

theorem Algebra.exists_algebraicIndependent_of_le_trdeg {R S : Type*} [CommRing R]
    [Nontrivial R] [CommRing S] [NoZeroDivisors S] [Algebra R S] [FaithfulSMul R S] {n : ℕ}
    (le : n ≤ Algebra.trdeg R S) : ∃ x : Fin n → S, AlgebraicIndependent R x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R S
  obtain ⟨f⟩ : Nonempty (Fin n ↪ s) := by
    simpa [← Cardinal.lift_mk_le', hs.cardinalMk_eq_trdeg] using le
  exact ⟨_, hs.1.comp f f.injective⟩

theorem Algebra.IsAlgebraic.countable (R A : Type*) [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A] [Countable R] [Algebra.IsAlgebraic R A] :
    Countable A :=
  countable_univ_iff.1 <| (Algebraic.countable R A).mono fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a

theorem Algebra.trdeg_eq_cardinalMk_of_uncountable (R L : Type*) [CommRing R] [Countable R]
    [Field L] [IsAlgClosed L] [Uncountable L] [Algebra R L] [FaithfulSMul R L] :
    trdeg R L = #L := by
  have := (algebraMap R L).domain_nontrivial
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis R L
  simpa [basis.cardinalMk_eq_trdeg, eq_comm] using
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ basis mk_le_aleph0
      aleph0_lt_mk

section Uncountable

variable (k L : Type*) [Field k] [Countable k] [Field L] [IsAlgClosed L] [Algebra k L]
  [Uncountable L]

theorem Algebra.aleph0_le_trdeg_of_uncountable : ℵ₀ ≤ trdeg k L :=
  aleph0_lt_mk.le.trans_eq (trdeg_eq_cardinalMk_of_uncountable k L).symm

theorem Algebra.exists_algebraicIndependent (n : ℕ) : ∃ x : Fin n → L, AlgebraicIndependent k x :=
  exists_algebraicIndependent_of_le_trdeg
    (natCast_le_aleph0.trans (aleph0_le_trdeg_of_uncountable k L))

end Uncountable

section Selection

variable {k : Type*} [Field k] [IsDomain A] [Algebra k A] {x : ι → A}

variable (k x) in
theorem exists_isTranscendenceBasis_restrict [Algebra.IsAlgebraic (Algebra.adjoin k (range x)) A] :
    ∃ T : Set ι, IsTranscendenceBasis k fun i : T ↦ x i := by
  obtain ⟨t, subset, basis⟩ := exists_isTranscendenceBasis_subset (R := k) (range x)
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  exact ⟨T, (isTranscendenceBasis_image injOn).2 basis⟩

variable (x) in
theorem exists_isTranscendenceBasis_comp_of_isAlgebraic {n : ℕ}
    (hn : Algebra.trdeg k A = n) [Algebra.IsAlgebraic (Algebra.adjoin k (range x)) A] :
    ∃ T : Fin n → ι, IsTranscendenceBasis k (x ∘ T) := by
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k x
  obtain ⟨e⟩ : Nonempty (T ≃ Fin n) :=
    Cardinal.mk_eq_nat_iff.1 (by simpa [hn] using basis.lift_cardinalMk_eq_trdeg)
  exact ⟨fun i ↦ e.symm i, basis.comp_equiv e.symm⟩

theorem Algebra.exists_finset_isTranscendenceBasis_restrict [Finite ι]
    (generates : Algebra.adjoin k (range x) = ⊤) :
    ∃ T : Finset ι, IsTranscendenceBasis k fun i : T ↦ x i := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) A :=
    ⟨fun a ↦ isAlgebraic_algebraMap (⟨a, generates ▸ trivial⟩ : Algebra.adjoin k (range x))⟩
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k x
  lift T to Finset ι using T.toFinite
  exact ⟨T, basis⟩

end Selection

theorem AlgebraicIndependent.isAlgebraic_of_isAlgebraic_adjoin_range {E R L σ : Type*} [Field E]
    [Field R] [Field L] [Algebra E R] [Algebra R L] [Algebra E L] [IsScalarTower E R L] {u : σ → L}
    (hu : AlgebraicIndependent R u) {a : R}
    (algebraic : IsAlgebraic (IntermediateField.adjoin E (range u)) (algebraMap R L a)) :
    IsAlgebraic E a := by
  by_contra transcendental
  have larger : AlgebraicIndependent E (Sum.elim u fun _ : Unit ↦ algebraMap R L a) :=
    .sumElim_comp (algebraicIndependent_unique_type_iff.2 transcendental) hu
  have stays : Transcendental (Algebra.adjoin E (range u)) (algebraMap R L a) := by
    have last := larger.transcendental_adjoin (s := range .inl) (i := .inr ()) (by simp)
    rwa [← range_comp] at last
  exact stays (IntermediateField.isAlgebraic_adjoin_iff.1 algebraic)
