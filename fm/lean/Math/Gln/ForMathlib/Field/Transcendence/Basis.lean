import Gln.ForMathlib.Field.Adjoin
import Gln.ForMathlib.Field.LinearDisjointness.RegularExtension
later_mathlib

open IntermediateField MvPolynomial Set

universe u

section Field

variable {k L σ τ ι : Type*} [Field k] [Field L] [Algebra k L]

theorem AlgebraicIndependent.of_forall_mem_algebraicClosure {E : Type*} [Field E] [Algebra E L]
    {x : ι → L} (hx : AlgebraicIndependent k x)
    (mem : ∀ a, algebraMap E L a ∈ algebraicClosure k L) :
    AlgebraicIndependent E x :=
  let φ : E →+* _root_.algebraicClosure k L := (algebraMap E L).codRestrict _ mem
  .of_ringHom_of_comp_eq φ (RingHom.id L) hx.algebraicClosure φ.injective rfl

theorem IntermediateField.isTranscendenceBasis_of_isAlgebraic {E : IntermediateField k L}
    {x : σ → E} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ E, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x := by
  refine (AlgebraicIndependent.of_comp E.val independent).isTranscendenceBasis_iff_isAlgebraic.2
    ⟨fun a ↦ isAlgebraic_adjoin_iff.1 ?_⟩
  have in_L : IsAlgebraic ((adjoin k (range x)).map E.val) (a : L) := by
    rw [adjoin_map, ← range_comp]
    exact algebraic a a.2
  exact (isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ E.val) E.val E.val.injective rfl).1 in_L

theorem IntermediateField.isTranscendenceBasis_of_forall_isAlgebraic {s : Set L}
    {x : σ → adjoin k s} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ s, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x :=
  isTranscendenceBasis_of_isAlgebraic independent fun a ha ↦
    (isAlgebraic_algebraMap (⟨a, ha⟩ : adjoin k s)).of_intermediateField_adjoin algebraic

theorem MvPolynomial.algebraicIndependent_X_algebraicClosure (σ K : Type*) [Field K] :
    AlgebraicIndependent K
      (algebraMap (MvPolynomial σ K) (AlgebraicClosure (FractionRing (MvPolynomial σ K))) ∘ X) :=
  let F := FractionRing (MvPolynomial σ K)
  (algebraicIndependent_X σ K).map' (f := IsScalarTower.toAlgHom _ _ (AlgebraicClosure F))
    ((algebraMap F (AlgebraicClosure F)).injective.comp (IsFractionRing.injective _ F))

theorem algebraicIndependent_iff_linearIndependent_monomials {R A ι : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {x : ι → A} :
    AlgebraicIndependent R x ↔
      LinearIndependent R fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n := by
  have monomials : (fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n) =
      (aeval x).toLinearMap ∘ basisMonomials ι R := by
    ext m
    simp [aeval_monomial]
  rw [monomials]
  exact ⟨fun hx => (basisMonomials ι R).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hx),
    LinearMap.injective_of_linearIndependent (basisMonomials ι R).span_eq⟩

theorem AlgebraicIndependent.linearIndependent_monomials_mul {k K σ ι : Type*} [Field k] [Field K]
    [Algebra k K] {x : σ → K} (hx : AlgebraicIndependent k x) {b : ι → K}
    (hb : LinearIndependent (adjoin k (range x)) b) :
    LinearIndependent k fun p : (σ →₀ ℕ) × ι => (p.1.prod fun i n => x i ^ n) * b p.2 := by
  let x' (i : σ) : adjoin k (range x) := ⟨x i, subset_adjoin k _ (mem_range_self i)⟩
  have independent : AlgebraicIndependent k x' := .of_comp (val _) hx
  simpa [x', IntermediateField.smul_def, Finsupp.prod] using
    linearIndependent_smul (algebraicIndependent_iff_linearIndependent_monomials.1 independent) hb

theorem Algebra.EssFiniteType.trans {W : Type*} [Field W] [Algebra k W] [Algebra W L]
    [IsScalarTower k W L] (base : EssFiniteType k W) (fibre : EssFiniteType W L) :
    EssFiniteType k L :=
  .comp k W L

theorem Algebra.EssFiniteType.tower_top {W : Type*} [Field W] [Algebra k W] [Algebra W L]
    [IsScalarTower k W L] (fg : EssFiniteType k L) : EssFiniteType W L :=
  .of_comp k W L

theorem IsTranscendenceBasis.finiteDimensional_adjoin [Algebra.EssFiniteType k L] {z : σ → L}
    (hz : IsTranscendenceBasis k z) : FiniteDimensional (adjoin k (range z)) L :=
  have := hz.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range z)) L
  Algebra.finite_of_essFiniteType_of_isAlgebraic

attribute [local instance] MvPolynomial.algebraMvPolynomial in
open IntermediateField.algebraAdjoinAdjoin in
theorem Module.Finite.of_isAlgebraic_of_essFiniteType (F W L : Type*) [Field F] [Field W]
    [Field L] [Algebra F W] [Algebra W L] [Algebra F L] [IsScalarTower F W L]
    [Algebra.IsAlgebraic F W] [Algebra.EssFiniteType F L] : Module.Finite F W := by
  obtain ⟨κ, t, ht⟩ := exists_isTranscendenceBasis' F L
  let A := Algebra.adjoin F (Set.range t)
  have finite : Module.rank A L < .aleph0 := by
    have := ht.finiteDimensional_adjoin
    rw [← IsFractionRing.rank_right_eq A (adjoin F (Set.range t))]
    exact Module.rank_lt_aleph0 _ L
  have le : (Module.rank (MvPolynomial κ F) (MvPolynomial κ W)).lift ≤ (Module.rank A L).lift :=
    lift_rank_le_of_surjective_injective ht.1.aevalEquiv (aeval (R := W) t).toAddMonoidHom
      ht.1.aevalEquiv.surjective (ht.1.extendScalars W)
      fun P Q ↦ by simp [Algebra.smul_def, aeval_map_algebraMap]
  rw [← Module.rank_lt_aleph0_iff]
  simpa [rank_mvPolynomial_mvPolynomial] using le.trans_lt (Cardinal.lift_lt_aleph0.2 finite)

theorem Algebra.EssFiniteType.of_algHom {W : Type*} [Field W] [Algebra k W]
    (fg : EssFiniteType k L) (j : W →ₐ[k] L) : EssFiniteType k W := by
  algebraize [j.toRingHom]
  obtain ⟨κ, x, hx⟩ := exists_isTranscendenceBasis' k W
  have : Finite κ := finite_of_algebraicIndependent (hx.1.map' (f := j) j.injective)
  let F := IntermediateField.adjoin k (range x)
  have : Algebra.IsAlgebraic F W := hx.isAlgebraic_field
  have : Algebra.EssFiniteType F L := .of_comp k F L
  have : Module.Finite F W := .of_isAlgebraic_of_essFiniteType F W L
  exact .comp k F W

end Field

theorem IsTranscendenceBasis.injective_of_algebraicIndependent_comp {K A B ι : Type*} [Field K]
    [CommRing A] [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] {t : ι → A}
    (ht : IsTranscendenceBasis K t) {φ : A →ₐ[K] B} (hφ : AlgebraicIndependent K (φ ∘ t)) :
    Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).2 fun a ha => ?_
  by_contra ne_zero
  obtain ⟨⟨z, hz⟩, z_ne_zero, (dvd : a ∣ z)⟩ :=
    (ht.isAlgebraic.isAlgebraic a).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero ne_zero)
  obtain ⟨c, (rfl : aeval t c = z)⟩ := (Algebra.adjoin_range_eq_range_aeval K t).le hz
  have vanishes : aeval (φ ∘ t) c = 0 := by
    simpa [ha, comp_aeval_apply, Function.comp_def] using map_dvd φ dvd
  exact z_ne_zero (Subtype.ext (by simp [hφ.eq_zero_of_aeval_eq_zero c vanishes]))

theorem AlgHom.injective_of_algebraicIndependent {K B : Type*} {A ι : Type u} [Field K] [CommRing A]
    [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) {y : ι → B}
    (hy : AlgebraicIndependent K y) (mem : ∀ i, y i ∈ Set.range φ)
    (finite : Algebra.trdeg K A < Cardinal.aleph0) (le : Algebra.trdeg K A ≤ Cardinal.mk ι) :
    Function.Injective φ := by
  obtain ⟨t, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 mem)
  have basis := (hy.of_comp φ).isTranscendenceBasis_of_trdeg_le finite le
  exact basis.injective_of_algebraicIndependent_comp hy

theorem IsTranscendenceBasis.isAlgebraic_apply {L F ι : Type*} [Field L] [Field F] [Algebra L F]
    {x : ι → F} {K B : Type*} [CommRing K] [CommRing B] [IsDomain B]
    [Algebra L K] [Algebra L B] [Algebra K B] [IsScalarTower L K B]
    (hx : IsTranscendenceBasis L x) (χ : F →ₐ[L] B) (S : Subalgebra K B) (mem : ∀ i, χ (x i) ∈ S)
    (f : F) : IsAlgebraic S (χ f) :=
  (hx.isAlgebraic.isAlgebraic f).algHom_of_forall_mem χ S (forall_mem_range.2 mem)
