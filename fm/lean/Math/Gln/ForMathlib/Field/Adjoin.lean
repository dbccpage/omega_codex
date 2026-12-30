import Gln.ForMathlib.Field.Automorphism.Galois

open IntermediateField Set

instance IntermediateField.isScalarTower_of_isScalarTower {k E L : Type*} [Field k] [Field E]
    [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    (C : IntermediateField E L) : IsScalarTower k C L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem AlgHom.exists_comp_eq_of_forall_mem_range {R A B C : Type*} [CommRing R] [Ring A] [Ring B]
    [Ring C] [Algebra R A] [Algebra R B] [Algebra R C] {j : B →ₐ[R] C}
    (injective : Function.Injective j) (f : A →ₐ[R] C) (mem : ∀ a, f a ∈ j.range) :
    ∃ g : A →ₐ[R] B, ∀ a, j (g a) = f a :=
  let e := AlgEquiv.ofInjective j injective
  ⟨e.symm.toAlgHom.comp (f.codRestrict j.range mem),
    fun _ ↦ congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem RingHom.exists_comp_eq_of_forall_mem_range {A B C : Type*} [Ring A] [Ring B] [Ring C]
    {j : B →+* C} (injective : Function.Injective j) (f : A →+* C) (mem : ∀ a, ∃ b, j b = f a) :
    ∃ g : A →+* B, ∀ a, j (g a) = f a :=
  have ⟨g, hg⟩ := j.toIntAlgHom.exists_comp_eq_of_forall_mem_range injective f.toIntAlgHom mem
  ⟨g, hg⟩

section Generators

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
theorem IntermediateField.adjoin_preimage_val_eq_top (S : Set K) :
    adjoin k (Subtype.val ⁻¹' S : Set (adjoin k S)) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin, lift_top, image_preimage_eq_of_subset (by simp)]

theorem Algebra.EssFiniteType.of_adjoin_eq_top {S : Set K} (finite : S.Finite)
    (top : IntermediateField.adjoin k S = ⊤) : EssFiniteType k K :=
  fg_top_iff.1 (top ▸ fg_adjoin_of_finite finite)

variable (k) in
theorem IntermediateField.adjoin_range_coord_eq_top {τ : Type*} (x : τ → K) :
    adjoin k (range fun i ↦
      (⟨x i, subset_adjoin k _ (mem_range_self i)⟩ : adjoin k (range x))) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin, lift_top, ← range_comp]
  rfl

theorem IntermediateField.map_mem_of_adjoin_eq_top {L : Type*} [Field L] {s : Set K}
    (top : adjoin k s = ⊤) (f : K →+* L) {S : Subfield L}
    (constants : ∀ c, f (algebraMap k K c) ∈ S) (generators : ∀ a ∈ s, f a ∈ S) (a : K) : f a ∈ S :=
  adjoin_le_subfield k s (K := S.comap f) (range_subset_iff.mpr constants) generators
    (top.ge mem_top)

theorem AlgHom.exists_comp_eq_of_adjoin_eq_top {M L : Type*} [Field M] [Field L] [Algebra k M]
    [Algebra k L] (j : M →ₐ[k] L) (f : K →ₐ[k] L) {s : Set K} (top : adjoin k s = ⊤)
    (mem : ∀ a ∈ s, f a ∈ range j) : ∃ g : K →ₐ[k] M, ∀ a, j (g a) = f a :=
  have le : ⊤ ≤ j.fieldRange.comap f := top ▸ adjoin_le_iff.2 mem
  j.exists_comp_eq_of_forall_mem_range j.injective f fun _ ↦ le trivial

theorem IntermediateField.adjoin_image_union_eq_top {L : Type*} [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] {S : Set K} {T : Set L} (hS : adjoin k S = ⊤)
    (hT : adjoin K T = ⊤) : adjoin k (algebraMap K L '' S ∪ T) = ⊤ := by
  let M := adjoin k (algebraMap K L '' S ∪ T)
  have lower : ∀ a, algebraMap K L a ∈ M :=
    map_mem_of_adjoin_eq_top hS (algebraMap K L) (S := M.toSubfield)
      (fun c ↦ by simp [← IsScalarTower.algebraMap_apply])
      fun a ha ↦ subset_adjoin _ _ (.inl ⟨a, ha, rfl⟩)
  exact eq_top_iff.2 fun z _ ↦ map_mem_of_adjoin_eq_top hT (.id L) (S := M.toSubfield) lower
    (fun a ha ↦ subset_adjoin _ _ (.inr ha)) z

theorem IntermediateField.adjoin_simple_inv (f : K) : k⟮f⁻¹⟯ = k⟮f⟯ :=
  eq_of_forall_ge_iff fun F ↦ by simp only [adjoin_simple_le_iff, inv_mem_iff]

theorem IntermediateField.finrank_iSup_le_prod {ι : Type*} [Fintype ι]
    (F : ι → IntermediateField k K) :
    Module.finrank k ↥(⨆ i, F i) ≤ ∏ i, Module.finrank k (F i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact IntermediateField.finrank_bot.le
  | insert i s hi ih => grw [Finset.sup_insert, Finset.prod_insert hi, finrank_sup_le, ih]

theorem IntermediateField.finrank_normalClosure_le (L : Type*) [Field L] [Algebra k L]
    [FiniteDimensional k K] :
    Module.finrank k (normalClosure k K L) ≤ Module.finrank k K ^ Module.finrank k K := by
  have conjugate (f : K →ₐ[k] L) : Module.finrank k f.fieldRange = Module.finrank k K :=
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  grw [normalClosure_def, finrank_iSup_le_prod, Finset.prod_congr rfl fun f _ ↦ conjugate f,
    Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card, card_algHom_le_finrank]
  exact Module.finrank_pos

section FractionRing

variable {S : Set K}

theorem AlgHom.isFractionRing_of_adjoin_eq_top {O A : Type*} [CommRing O] [CommRing A]
    [Algebra O A] [Algebra O k] [IsFractionRing O k] [Algebra O K] [IsScalarTower O k K]
    (f : A →ₐ[O] K) (hf : Function.Injective f) (top : adjoin k S = ⊤) (subset : S ⊆ Set.range f) :
    letI := f.toAlgebra
    IsFractionRing A K := by
  let := f.toAlgebra
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 hf
  let E := Subfield.closure (f.toRingHom.range : Set K)
  have base (a : O) : algebraMap O K a ∈ E := Subfield.subset_closure ⟨_, f.commutes a⟩
  have constants (c : k) : algebraMap k K c ∈ E := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) c
    simpa [← IsScalarTower.algebraMap_apply] using div_mem (base a) (base b)
  refine .of_field A K fun z ↦ ?_
  have mem : z ∈ E :=
    map_mem_of_adjoin_eq_top top (.id K) constants (subset.trans Subfield.subset_closure) z
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at mem
  obtain ⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, rfl⟩ := mem
  exact ⟨r, s, rfl⟩

theorem Subalgebra.isFractionRing_of_adjoin_eq_top {R : Subalgebra k K} (top : adjoin k S = ⊤)
    (subset : S ⊆ R) : IsFractionRing R K :=
  R.val.isFractionRing_of_adjoin_eq_top Subtype.val_injective top fun a ha ↦ ⟨⟨a, subset ha⟩, rfl⟩

variable (k) in
theorem Algebra.finiteType_integralClosure_adjoin {O : Type*} [CommRing O] [IsNoetherianRing O]
    [Algebra O k] [IsFractionRing O k] [Algebra O K] [IsScalarTower O k K] [Finite S]
    [IsIntegrallyClosed (adjoin O S)] [FiniteDimensional (IntermediateField.adjoin k S) K]
    [Algebra.IsSeparable (IntermediateField.adjoin k S) K] :
    FiniteType O (integralClosure (adjoin O S) K) := by
  let A := adjoin O S
  let E := IntermediateField.adjoin k S
  let f : A →ₐ[O] E := Subalgebra.inclusion (T := E.toSubalgebra.restrictScalars O)
    (adjoin_le (IntermediateField.subset_adjoin k S))
  algebraize [f.toRingHom]
  have : IsFractionRing A E := f.isFractionRing_of_adjoin_eq_top (Subalgebra.inclusion_injective _)
    (adjoin_preimage_val_eq_top k S) fun a ha ↦ ⟨⟨a, subset_adjoin ha⟩, rfl⟩
  have : IsScalarTower A E K := .of_algebraMap_eq' rfl
  have : FiniteType O A := .adjoin_of_finite S.toFinite
  have := FiniteType.isNoetherianRing O A
  have := IsScalarTower.subalgebra' A K K (integralClosure A K)
  have finite : Module.Finite A (integralClosure A K) := IsIntegralClosure.finite A E K _
  exact .trans (S := A) ‹_› finite.finiteType

variable {A L : Type*} [CommRing A] [Algebra k A] [Field L] [Algebra k L]

theorem AlgHom.exists_comp_eq_of_ker_eq {f : A →ₐ[k] K} {g : A →ₐ[k] L}
    (ker_eq : RingHom.ker f = RingHom.ker g) (top : adjoin k S = ⊤) (subset : S ⊆ Set.range f) :
    ∃ α : K →ₐ[k] L, ∀ a, α (f a) = g a := by
  let := (Ideal.kerLiftAlg f).toAlgebra
  have : IsFractionRing (A ⧸ RingHom.ker f) K :=
    (Ideal.kerLiftAlg f).isFractionRing_of_adjoin_eq_top (Ideal.kerLiftAlg_injective f) top
      (subset.trans (range_subset_iff.2 fun a ↦ ⟨Ideal.Quotient.mk _ a, rfl⟩))
  have injective : Function.Injective (Ideal.Quotient.liftₐ _ g ker_eq.le) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ ker_eq.ge
  exact ⟨IsFractionRing.liftAlgHom injective,
    fun a ↦ IsFractionRing.lift_algebraMap (K := K) injective (Ideal.Quotient.mk _ a)⟩

theorem Transcendental.exists_algHom_apply_eq {t : K} (ht : Transcendental k t)
    (generates : k⟮t⟯ = ⊤) {τ : L} (hτ : Transcendental k τ) : ∃ φ : K →ₐ[k] L, φ t = τ := by
  rw [transcendental_iff_ker_eq_bot] at ht hτ
  obtain ⟨φ, hφ⟩ := AlgHom.exists_comp_eq_of_ker_eq (ht.trans hτ.symm) generates
    (singleton_subset_iff.2 ⟨.X, by simp⟩)
  exact ⟨φ, by simpa using hφ .X⟩

open MvPolynomial in
theorem IntermediateField.exists_aeval_ne_zero_eq_div {ι : Type*} {x : ι → K} {a : K}
    (ha : a ∈ adjoin k (range x)) :
    ∃ p q : MvPolynomial ι k, aeval x q ≠ 0 ∧ a = aeval x p / aeval x q := by
  obtain ⟨p, q, eq⟩ := (mem_adjoin_range_iff k x a).1 ha
  by_cases zero : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [eq, zero]⟩
  · exact ⟨p, q, zero, eq⟩

end FractionRing

section Compositum

variable {F L : Type*} [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L] {j : K →ₐ[k] L}

theorem IntermediateField.adjoin_range_comp_of_adjoin_eq_top {ι : Type*} (j : K →ₐ[k] L) {x : ι → K}
    (hx : adjoin k (range x) = ⊤) : adjoin F (range (j ∘ x)) = adjoin F (range j) := by
  have le : j.fieldRange ≤ (adjoin F (range (j ∘ x))).restrictScalars k := by
    rw [AlgHom.fieldRange_eq_map, ← hx, adjoin_map, adjoin_le_iff, ← range_comp]
    exact subset_adjoin F _
  exact (adjoin.mono _ _ _ (range_comp_subset_range x j)).antisymm (adjoin_le_iff.2 le)

theorem Algebra.EssFiniteType.of_adjoin_range_eq_top (fg : EssFiniteType k K)
    (top : IntermediateField.adjoin F (range j) = ⊤) : EssFiniteType F L :=
  have ⟨T, hT⟩ := fg_top k K
  have gen : IntermediateField.adjoin k (range ((↑) : T → K)) = ⊤ := by simpa using hT
  .of_adjoin_eq_top (finite_range _) ((adjoin_range_comp_of_adjoin_eq_top j gen).trans top)

theorem IntermediateField.exists_algHom_of_adjoin_range_eq {E : IntermediateField F L}
    (hE : adjoin F (range j) = E) :
    ∃ j' : K →ₐ[k] E, adjoin F (range j') = ⊤ ∧ ∀ a, (j' a : L) = j a := by
  refine ⟨j.codRestrict (E.toSubalgebra.restrictScalars k) fun a ↦
    hE.le (subset_adjoin F _ ⟨a, rfl⟩), ?_, fun _ ↦ rfl⟩
  rw [← lift_inj, lift_adjoin, lift_top, ← range_comp]
  exact hE

end Compositum

end Generators

section Domain

variable {R F A B : Type*} [CommRing R] [CommRing F] [IsDomain F] [CommRing A] [CommRing B]
  [IsDomain B] [Algebra R A] {a : A} {Y : Set A}

theorem IsAlgebraic.map_of_isAlgebraic_adjoin [Algebra F B]
    (ha : IsAlgebraic (Algebra.adjoin R Y) a) {j : A →+* B} (injective : Function.Injective j)
    (hR : ∀ r : R, IsAlgebraic F (j (algebraMap R A r))) (hY : ∀ y ∈ Y, IsAlgebraic F (j y)) :
    IsAlgebraic F (j a) := by
  let E := Subalgebra.algebraicClosure F B
  have le : (Algebra.adjoin R Y).toSubring ≤ E.toSubring.comap j := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    exact union_subset (range_subset_iff.2 hR) hY
  let φ : Algebra.adjoin R Y →+* E := j.restrict _ _ le
  have over_E : IsAlgebraic E (j a) :=
    ha.ringHom_of_comp_eq φ j (fun _ _ eq ↦ Subtype.ext (injective congr($eq))) rfl
  exact over_E.restrictScalars F

theorem IsAlgebraic.of_isAlgebraic_adjoin [IsDomain A] [Algebra F A]
    (ha : IsAlgebraic (Algebra.adjoin R Y) a) (hR : ∀ r : R, IsAlgebraic F (algebraMap R A r))
    (hY : ∀ y ∈ Y, IsAlgebraic F y) : IsAlgebraic F a :=
  ha.map_of_isAlgebraic_adjoin (j := .id A) Function.injective_id hR hY

end Domain

section Field

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {s : Set K} {a : K}

variable (k) in
theorem IntermediateField.isAlgebraic_adjoin_of_mem (ha : a ∈ s) : IsAlgebraic (adjoin k s) a :=
  isAlgebraic_algebraMap (⟨a, subset_adjoin k s ha⟩ : adjoin k s)

theorem IsAlgebraic.of_intermediateField_adjoin {E : Type*} [Field E] [Algebra k E] [Algebra E K]
    [IsScalarTower k E K] (ha : IsAlgebraic (adjoin k s) a) (hs : ∀ b ∈ s, IsAlgebraic E b) :
    IsAlgebraic E a :=
  (isAlgebraic_adjoin_iff.1 ha).of_isAlgebraic_adjoin
    (fun c ↦ (isAlgebraic_algebraMap c).tower_top E)
    hs

theorem Algebra.isAlgebraic_adjoin_of_adjoin_eq_top {S : Set K}
    (top : IntermediateField.adjoin k S = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin k S) K :=
  isAlgebraic_adjoin_iff_top.1 ⟨fun a ↦
    isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : IntermediateField.adjoin k S)⟩

theorem Subalgebra.isAlgebraic_of_adjoin_eq_top (B : Subalgebra k K) {t : Set K}
    (gen : IntermediateField.adjoin k t = ⊤) (alg : ∀ a ∈ t, _root_.IsAlgebraic B a) :
    Algebra.IsAlgebraic B K :=
  ⟨fun a ↦ ((Algebra.isAlgebraic_adjoin_of_adjoin_eq_top gen).isAlgebraic a).of_isAlgebraic_adjoin
    (fun c ↦ isAlgebraic_algebraMap (algebraMap k B c)) alg⟩

theorem AlgebraicIndependent.isTranscendenceBasis_of_adjoin_eq_top {σ : Type*} {x : σ → K}
    (hx : AlgebraicIndependent k x) (top : adjoin k (range x) = ⊤) : IsTranscendenceBasis k x :=
  hx.isTranscendenceBasis_iff_isAlgebraic.2 (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top)

end Field

theorem IsAlgebraic.algHom_of_forall_mem {L F K B : Type*} [Field L] [Field F] [Algebra L F]
    [CommRing K] [CommRing B] [IsDomain B] [Algebra L K] [Algebra L B] [Algebra K B]
    [IsScalarTower L K B] {s : Set F} {a : F} (ha : IsAlgebraic (Algebra.adjoin L s) a)
    (χ : F →ₐ[L] B) (S : Subalgebra K B) (mem : ∀ b ∈ s, χ b ∈ S) : IsAlgebraic S (χ a) :=
  have inside {b : B} (hb : b ∈ S) : IsAlgebraic S b := isAlgebraic_algebraMap (⟨b, hb⟩ : S)
  ha.map_of_isAlgebraic_adjoin χ.injective
    (fun c ↦ inside (χ.commutes c ▸ (S.restrictScalars L).algebraMap_mem c))
    fun b hb ↦ inside (mem b hb)

theorem IsAlgebraic.adjoin_restrictScalars (R : Type*) {K S : Type*} [CommRing R] [CommRing K]
    [CommRing S] [IsDomain S] [Algebra R K] [Algebra K S] [Algebra R S] [IsScalarTower R K S]
    [FaithfulSMul R S] [Algebra.IsAlgebraic R K] {s : Set S} {x : S}
    (hx : IsAlgebraic (Algebra.adjoin K s) x) : IsAlgebraic (Algebra.adjoin R s) x :=
  hx.of_isAlgebraic_adjoin
    (fun a ↦ (Algebra.IsAlgebraic.isAlgebraic (R := R) a).algebraMap.extendScalars
      fun _ _ eq ↦ FaithfulSMul.algebraMap_injective R S (congrArg Subtype.val eq))
    fun y hy ↦ isAlgebraic_algebraMap (⟨y, Algebra.subset_adjoin hy⟩ : Algebra.adjoin R s)
