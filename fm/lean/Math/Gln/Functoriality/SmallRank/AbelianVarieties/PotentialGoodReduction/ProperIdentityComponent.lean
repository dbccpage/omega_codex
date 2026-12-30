import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianAbelianSchemeOfProperIdentityComponent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianExistenceHenselian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianTorsionPointUniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace Crystallinity.PotentialGoodReduction
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.GoodReductionCriterion₂

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem dual_ker {κ : Type} [Field κ] (P : PrimeSpectrum (DualNumber κ)) (x : DualNumber κ) :
    x ∈ P.asIdeal ↔ TrivSqZeroExt.fst x = 0 := by
  constructor
  · intro hx
    by_contra h
    exact P.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 h)))
  · intro h
    refine P.2.mem_of_pow_mem 2 ?_
    have : x ^ 2 = 0 := by
      rw [sq]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [h]
      · simp [h]
    rw [this]; exact Ideal.zero_mem _

instance dual_sub {κ : Type} [Field κ] : Subsingleton (Sp (DualNumber κ)) := by
  refine ⟨fun P Q => ?_⟩
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  exact (dual_ker P x).trans (dual_ker Q x).symm

theorem exists_proper_identityComponent (hSP : SPp) {p : ℕ} {c : D.Z} (hp : p.Prime) (dv : IsDivisionOrderCompletion D p c) {κ : Type} [Field κ] [IsAlgClosed κ]
    {G : SmallScheme₄} (f : G ⟶ Sp κ) [IsSeparated f] [QuasiCompact f] [SmoothOfRelativeDimension D.g f]
    (L : RelativeGroupLaw κ f) (hc : L.IsCommutative) (act : D.O → SchemeHomOver f f) (ha : Ac L act)
    (ht : IsTangentSurjective L L (RingHom.id κ) (act c).1) (m : ℕ) (hm : (m : κ) ≠ 0)
    (T : Set (AdditivePoints L hc (𝟙 _))) (hT : T.Infinite) (hTm : ∀ x ∈ T, ∃ n : ℕ, m ^ n • x = 0) :
    ∃ (G₀ : SmallScheme₄) (i : G₀ ⟶ G), IsOpenImmersion i ∧ IsClosedImmersion i ∧ IsProper (i ≫ f) ∧
      Set.range i = connectedComponent ((L.one (𝟙 _)).1 (closedPoint κ)) := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth D.g f
  obtain ⟨G₀, i, L₀, ho, hcl, hirr, hr, hm', hc₀, S, hS, hcov⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex κ L
  refine ⟨G₀, i, ho, hcl, ?_, hr⟩
  replace hc₀ : L₀.IsCommutative := hc₀ hc
  have had : IsAdditiveOnPoints L L₀ i := fun t' _ x' y' _ _ hx hy =>
    (congrArg Subtype.val (hm' t' x' y')).trans (mul_val L hx.symm hy.symm)
  let θ := had.hom hc hc₀ (φ := 𝟙 _) (Category.comp_id _).symm (𝟙 _) (𝟙 _) (Category.comp_id _)
  have hθ : Function.Injective θ := fun x y h => Subtype.ext ((cancel_mono i).1 (congrArg Subtype.val h))
  have hfin : Finite (AdditivePoints L hc (𝟙 _) ⧸ θ.range) := by
    haveI := hS.to_subtype
    refine Finite.of_surjective (fun s : S => (QuotientAddGroup.mk (s.1 : AdditivePoints L hc (𝟙 _)) : _ ⧸ θ.range)) ?_
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨s, hs, a, rfl⟩ := hcov x
    refine ⟨⟨s, hs⟩, QuotientAddGroup.eq.2 ⟨a, ?_⟩⟩
    exact (neg_add_cancel_left (G := AdditivePoints L hc (𝟙 _)) s (θ a)).symm
  obtain ⟨x, hx, y, hy, hxy, hq⟩ := hT.exists_ne_map_eq_of_mapsTo
    (f := fun x => (QuotientAddGroup.mk x : AdditivePoints L hc (𝟙 _) ⧸ θ.range)) (Set.mapsTo_univ _ _) Set.finite_univ
  obtain ⟨a, haθ⟩ := QuotientAddGroup.eq.1 hq
  obtain ⟨n₁, hn₁⟩ := hTm x hx
  obtain ⟨n₂, hn₂⟩ := hTm y hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at haθ
    exact hxy (neg_add_eq_zero.1 haθ.symm)
  have hta : (m ^ (n₁ + n₂)) • a = 0 := hθ (by
    rw [map_nsmul, haθ, map_zero, smul_add, smul_neg, pow_add, mul_comm, mul_smul, hn₁, mul_comm, mul_smul, hn₂]
    simp)
  have hsub : ∀ b, Set.range (i ≫ (act b).1) ⊆ Set.range i := fun b => by
    have h1 : (act b).1 ((L.one (𝟙 _)).1 (closedPoint κ)) = (L.one (𝟙 _)).1 (closedPoint κ) := by
      rw [← Scheme.Hom.comp_apply, IsGroupLawEndo.one L (act b).2 (ha.hm b) hc]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hr]
    refine (Continuous.image_connectedComponent_subset (act b).1.continuous _).trans ?_
    rw [h1]
  let a₀ : D.O → SchemeHomOver (i ≫ f) (i ≫ f) := fun b =>
    ⟨IsOpenImmersion.lift i (i ≫ (act b).1) (hsub b), by
      rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, (act b).2]⟩
  have e : ∀ b, (a₀ b).1 ≫ i = i ≫ (act b).1 := fun b => IsOpenImmersion.lift_fac _ _ _
  haveI : SmoothOfRelativeDimension D.g (i ≫ f) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + D.g) (i ≫ f))
  let up : ∀ {T : SmallScheme₄} {t : T ⟶ Sp κ}, SchemeHomOver t (i ≫ f) → SchemeHomOver t f :=
    fun x => ⟨x.1 ≫ i, by rw [Category.assoc, x.2]⟩
  have one' : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ), (L₀.one t).1 ≫ i = (L.one t).1 := fun t =>
    congrArg Subtype.val (map_zero (had.hom hc hc₀ (φ := 𝟙 _) (Category.comp_id _).symm t t (Category.comp_id _)))
  have hac : Ac L₀ a₀ := by
    refine ⟨fun b T t x y x' y' hx hy => ?_, ?_, fun b b' => ?_, fun b b' => ?_⟩
    · rw [← cancel_mono i, Category.assoc, e, ← Category.assoc, had t t x y (up x) (up y) rfl rfl,
        had t t x' y' (up x') (up y') rfl rfl]
      refine ha.hm b t _ _ _ _ ?_ ?_ <;> simp [up, e, hx, hy]
    · rw [← cancel_mono i, e, ha.one]; simp
    · rw [← cancel_mono i, e, ha.mul, Category.assoc, e, reassoc_of% (e b')]
    · apply Subtype.ext
      rw [← cancel_mono i, e, ha.add, had _ _ _ _ (up _) (up _) rfl rfl]
      exact comp_mul L i _ _ (e b) (e b')
  have tan : IsTangentSurjective L₀ L₀ (RingHom.id κ) (a₀ c).1 := by
    rintro x ⟨h1, h2⟩
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ht (x ≫ i) ⟨by rw [Category.assoc]; exact h1, by
      rw [← Category.assoc, h2, one']⟩
    have hrg : Set.range y ⊆ Set.range i := by
      rintro _ ⟨u, rfl⟩
      have hu : y u = (L.one (𝟙 _)).1 (closedPoint κ) := by
        have e0 : spm (RingHom.id κ) = 𝟙 _ := Spec.map_id _
        rw [Subsingleton.elim u (spm (TrivSqZeroExt.fstHom κ κ κ).toRingHom (closedPoint κ)),
          ← Scheme.Hom.comp_apply, hy2, e0]
      rw [hu, hr]; exact mem_connectedComponent
    have hy0 : IsOpenImmersion.lift i y hrg ≫ i = y := IsOpenImmersion.lift_fac _ _ _
    refine ⟨IsOpenImmersion.lift i y hrg, ⟨?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, hy0]; exact hy1
    · rw [← cancel_mono i, Category.assoc, hy0, hy2, one']
    · rw [← cancel_mono i, Category.assoc, e, ← Category.assoc, hy0, hy3]
  exact hSP k D p c κ G₀ (i ≫ f) L₀ hc₀ a₀ (m ^ (n₁ + n₂)) a hp dv hac tan
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ hm) ha0 hta
end Crystallinity.PotentialGoodReduction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace Crystallinity.PotentialGoodReduction
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.GoodReductionCriterion₂

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem isProper_specialFibre_identityComponent (hSP : SPp) {p : ℕ} {c : D.Z} (hp : p.Prime) (dv : IsDivisionOrderCompletion D p c) {R : Type} [CommRing R] [IsLocalRing R]
    {κ : Type} [Field κ] [IsAlgClosed κ] (χ : ResidueField R →+* κ) (hχ : χ.IsIntegral) {B : SmallScheme₄}
    (f : B ⟶ Sp R) [IsSeparated f] [QuasiCompact f] [SmoothOfRelativeDimension D.g f] (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) (act : D.O → SchemeHomOver f f) (ha : Ac L act)
    (ht : IsTangentSurjective L L (χ.comp (residue R)) (act c).1) (m : ℕ) (hm : (m : κ) ≠ 0)
    (T : Set (AdditivePoints L hc (spm χ ≫ spm (residue R)))) (hT : T.Infinite) (hTm : ∀ x ∈ T, ∃ n : ℕ, m ^ n • x = 0)
    (G₁ : SmallScheme₄) (i₁ : G₁ ⟶ pullback f (spm (residue R))) [IsOpenImmersion i₁]
    (h₁ : Set.range i₁ = connectedComponent (((L.baseChange (spm (residue R))).one (𝟙 _)).1
      (closedPoint (ResidueField R)))) : IsProper (i₁ ≫ pullback.snd f (spm (residue R))) := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth D.g f
  let φ := spm χ ≫ spm (residue R)
  let q := pullback.fst f φ
  let f' := pullback.snd f φ
  let L' := L.baseChange φ
  have hc' : L'.IsCommutative := RelativeGroupLaw.IsCommutative.baseChange φ hc
  have had : IsAdditiveOnPoints L L' q := isAdditiveOnPoints_baseChange L φ
  have w : q ≫ f = f' ≫ φ := pullback.condition
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := D.g)
  haveI : SmoothOfRelativeDimension D.g f' := MorphismProperty.pullback_snd _ _ inferInstance
  have inj : ∀ {T : SmallScheme₄} {t : T ⟶ Sp κ} (x y : SchemeHomOver t f'), x.1 ≫ q = y.1 ≫ q → x = y :=
    fun x y h => Subtype.ext (pullback.hom_ext h (x.2.trans y.2.symm))
  let a' : D.O → SchemeHomOver f' f' := fun b =>
    ⟨pullback.lift (q ≫ (act b).1) f' (by rw [Category.assoc, (act b).2, w]), pullback.lift_snd _ _ _⟩
  have e : ∀ b, (a' b).1 ≫ q = q ≫ (act b).1 := fun b => pullback.lift_fst _ _ _
  let up : ∀ {T : SmallScheme₄} {t : T ⟶ Sp κ}, SchemeHomOver t f' → SchemeHomOver (t ≫ φ) f :=
    fun x => ⟨x.1 ≫ q, by rw [Category.assoc, w, ← Category.assoc, x.2]⟩
  have ha' : Ac L' a' := by
    refine ⟨fun b T t x y x' y' hx hy => ?_, ?_, fun b b' => ?_, fun b b' => inj _ _ ?_⟩
    · refine congrArg Subtype.val (inj (NeronModelInfra.schemeHomOverComp (L'.mul t x y) (a' b)) _ ?_)
      rw [NeronModelInfra.schemeHomOverComp_coe, Category.assoc, e, ← Category.assoc,
        had t _ x y (up x) (up y) rfl rfl, had t _ _ _ (up _) (up _) rfl rfl]
      refine ha.hm b _ _ _ _ _ ?_ ?_ <;> simp [up, e, hx, hy]
    · refine congrArg Subtype.val (inj (a' 1) ⟨𝟙 _, Category.id_comp _⟩ ?_)
      rw [e, ha.one]; simp
    · refine congrArg Subtype.val (inj (a' _) (NeronModelInfra.schemeHomOverComp (a' b') (a' b)) ?_)
      rw [e, ha.mul, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, e, reassoc_of% (e b')]
    · rw [e, ha.add, had _ _ _ _ (up _) (up _) rfl rfl]
      exact comp_mul L q _ _ (e b) (e b')
  let θ := had.hom hc hc' w (𝟙 _) φ (Category.id_comp _)
  have hθ : Function.Bijective θ := ⟨fun x y h => inj _ _ (congrArg Subtype.val h), fun y =>
    ⟨⟨pullback.lift y.1 (𝟙 _) (y.2.trans (Category.id_comp _).symm), pullback.lift_snd _ _ _⟩,
      Subtype.ext (pullback.lift_fst _ _ _)⟩⟩
  let θ' := AddEquiv.ofBijective θ hθ
  have one' : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ), (L'.one t).1 ≫ q = (L.one (t ≫ φ)).1 := fun t =>
    congrArg Subtype.val (map_zero (had.hom hc hc' w t (t ≫ φ) rfl))
  have eρ : φ = spm (χ.comp (residue R)) := (GoodReductionCriterion₂.specMap_comp₁₂ _ _).symm
  have tan' : IsTangentSurjective L' L' (RingHom.id κ) (a' c).1 := by
    rintro x ⟨h1, h2⟩
    have e1 : spm (RingHom.id κ) ≫ φ = spm (χ.comp (residue R)) := by
      rw [show spm (RingHom.id κ) = 𝟙 _ from Spec.map_id _, Category.id_comp, eρ]
    have e2 : spm ((algebraMap κ (DualNumber κ)).comp (RingHom.id κ)) ≫ φ =
        spm ((algebraMap κ (DualNumber κ)).comp (χ.comp (residue R))) := by
      rw [eρ, ← GoodReductionCriterion₂.specMap_comp₁₂]
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ht (x ≫ q) ⟨by
      rw [Category.assoc, w, ← Category.assoc, h1, e2], by
      rw [← Category.assoc, h2, one', e1]⟩
    have hl : y ≫ f = spm ((algebraMap κ (DualNumber κ)).comp (RingHom.id κ)) ≫ φ := by rw [hy1, e2]
    have l1 : pullback.lift y _ hl ≫ q = y := pullback.lift_fst _ _ _
    have l2 : pullback.lift y _ hl ≫ f' = _ := pullback.lift_snd _ _ _
    refine ⟨pullback.lift y _ hl, ⟨l2, ?_⟩, ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ?_
        rw [show pullback.lift y _ hl ≫ pullback.fst f φ = y from l1, hy2]
        exact ((one' _).trans (by rw [e1])).symm
      · refine (Category.assoc _ _ _).trans ?_
        rw [show pullback.lift y _ hl ≫ pullback.snd f φ = _ from l2, ← h1, ← Category.assoc, h2]
    · refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ?_
        rw [show (a' c).1 ≫ pullback.fst f φ = q ≫ (act c).1 from e c, ← Category.assoc, l1, hy3]
      · refine (Category.assoc _ _ _).trans ?_
        rw [show (a' c).1 ≫ pullback.snd f φ = f' from (a' c).2, l2, h1]
  obtain ⟨G₀, i, ho, hcl, hp', hr⟩ := exists_proper_identityComponent hSP hp dv f' L' hc' a' ha' tan' m hm (θ'.symm '' T)
    (hT.image θ'.symm.injective.injOn) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := hTm x hx
      exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩)
  let r : pullback f φ ⟶ pullback f (spm (residue R)) :=
    pullback.lift q (f' ≫ spm χ) (by rw [w, Category.assoc])
  have pr : IsPullback r f' (pullback.snd f (spm (residue R))) (spm χ) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f (spm (residue R)))
    rw [show r ≫ _ = q from pullback.lift_fst _ _ _]
    exact IsPullback.of_hasPullback f φ
  haveI : IsIntegralHom (spm χ) := IsIntegralHom.SpecMap_iff.2 hχ
  haveI : UniversallyClosed r := MorphismProperty.of_isPullback pr.flip inferInstance
  haveI : UniversallyOpen r := MorphismProperty.of_isPullback pr.flip inferInstance
  have h1 : (L'.one (𝟙 _)).1 ≫ r = spm χ ≫ ((L.baseChange (spm (residue R))).one (𝟙 _)).1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, show r ≫ _ = q from pullback.lift_fst _ _ _, Category.assoc]
      refine (congrArg Subtype.val (map_zero θ)).trans ?_
      rw [show ((L.baseChange (spm (residue R))).one (𝟙 _)).1 ≫ _ = _ from
        congrArg Subtype.val (L.baseChangePointToBase_one (spm (residue R)) (𝟙 _))]
      exact (congrArg Subtype.val (L.one_natural _ φ (spm χ) (by rw [Category.id_comp]))).symm
    · rw [Category.assoc, pr.w, ← Category.assoc, (L'.one (𝟙 _)).2, Category.assoc,
        ((L.baseChange (spm (residue R))).one (𝟙 _)).2]; simp
  have h2 : r ((L'.one (𝟙 _)).1 (closedPoint κ)) = ((L.baseChange (spm (residue R))).one (𝟙 _)).1
      (closedPoint (ResidueField R)) := by
    rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  have h3 : Set.range (i ≫ r) = Set.range i₁ := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, h₁, ← h2]
    apply Set.Subset.antisymm
    · rw [hr]; exact Continuous.image_connectedComponent_subset r.continuous _
    · refine IsClopen.connectedComponent_subset ⟨r.isClosedMap _ i.isClosedEmbedding.isClosed_range,
        r.isOpenMap _ i.isOpenEmbedding.isOpen_range⟩ ⟨_, ?_, rfl⟩
      rw [hr]; exact mem_connectedComponent
  let h := IsOpenImmersion.lift i₁ (i ≫ r) h3.le
  have hh : h ≫ i₁ = i ≫ r := IsOpenImmersion.lift_fac _ _ _
  haveI : Surjective h := ⟨fun y => by
    obtain ⟨x, hx⟩ := h3.ge ⟨y, rfl⟩
    exact ⟨x, i₁.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hh, hx])⟩⟩
  haveI : UniversallyClosed (h ≫ i₁ ≫ pullback.snd f (spm (residue R))) := by
    rw [reassoc_of% hh, pr.w, ← Category.assoc]; infer_instance
  haveI := UniversallyClosed.of_comp_surjective h (i₁ ≫ pullback.snd f (spm (residue R)))
  exact {}

variable {R K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]

theorem card_torsionBy_prime_pow [CharZero K] [IsAlgClosure K Ω] {g : ℕ} (X : AbS K g) (ℓ : ℕ) (hℓ : ℓ.Prime) (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (X.P Ω) ((ℓ ^ n : ℕ) : ℤ)) = (ℓ ^ n) ^ (2 * g) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [← LevelStructurePoints.card_tors X (algebraMap K Ω) _ (pow_ne_zero n hℓ.ne_zero)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul])

theorem unipotent_of_torsion_sq_fixed (hT : TateModuleUnipotence) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [CharZero K] [Finite (ResidueField R)] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω) (ψ : R →+* A) [IsLocalHom ψ] (hψ : A.subtype.comp ψ = algebraMap R Ω)
    {g : ℕ} (X : AbS K g) (hl : IsUnit (ℓ : R))
    (h2 : ∀ (σ : Ω ≃ₐ[K] Ω) (x : X.P Ω), ℓ ^ 2 • x = 0 → spm (σ : Ω →+* Ω) ≫ x.1 = x.1) :
    letI := galPt X Ω
    ∀ τ ∈ A.inertiaSubgroupIn K, ∃ N : ℕ, ∀ (n : ℕ) (x : X.P Ω), ℓ ^ n • x = 0 →
      (fun y => τ • y - y)^[N] x = 0 := by
  letI := galPt X Ω
  intro τ hτ
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI := X.bundle.proper
  obtain ⟨p, hp⟩ := CharP.exists (ResidueField R)
  haveI := Fact.mk (CharP.char_is_prime (ResidueField R) p)
  have hpm : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hlp : ℓ.Coprime p := (Nat.coprime_primes hℓ.out Fact.out).2 fun h => hpm (h ▸ hl)
  have hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A := fun r => by
    rw [← IsScalarTower.algebraMap_apply, ← hψ]; exact (ψ r).2
  have htop : A ≠ ⊤ := by
    intro h
    have hp0 : (p : Ω) ≠ 0 := by
      haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    refine hpm (IsLocalHom.map_nonunit (f := ψ) _ (IsUnit.of_mul_eq_one ⟨(p : Ω)⁻¹, show (p : Ω)⁻¹ ∈ A from h.symm ▸ ValuationSubring.mem_top _⟩ (Subtype.ext ?_)))
    rw [map_natCast]
    exact mul_inv_cancel₀ hp0
  obtain ⟨d, φ, hd, -, -, hw⟩ :=
    ValuationSubring.exists_isFrobeniusAt_pow_forall_inertiaSubgroupIn_conj_mul_pow_inv_wild_of_isDiscreteValuationRing
      p hpm A hA htop (⊥ : IntermediateField K Ω)
  have h2' : ∀ (σ : Ω ≃ₐ[K] Ω) (x : X.P Ω), ℓ ^ 2 • x = 0 → σ • x = x := fun σ x hx => Subtype.ext (h2 σ x hx)
  exact unip (M := X.P Ω) hT ℓ (2 * g) (p ^ d)
    (le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hd.ne' p)) (card_torsionBy_prime_pow X ℓ hℓ.out) τ φ (h2' τ) (fun n y hy => by
      have e : φ * τ = (φ * τ * φ⁻¹ * (τ ^ p ^ d)⁻¹) * (τ ^ p ^ d * φ) := by group
      rw [e, mul_smul]
      set z := (τ ^ p ^ d * φ) • y
      have hz : ℓ ^ n • z = 0 := by rw [← smul_comm, hy, smul_zero]
      obtain ⟨L, z', hL, hz', -, -⟩ := ptField X.f z.1 z.2
      obtain ⟨a, ha⟩ := (hw τ hτ).2.2 (IntermediateField.normalClosure K L Ω)
      refine wild_fix ℓ p hlp _ (fun u hu => h2' _ u (by rw [sq, mul_smul, hu, smul_zero])) n a z hz
        (Subtype.ext ?_)
      show spm _ ≫ z.1 = z.1
      rw [← hz', ← Category.assoc, ← GoodReductionCriterion₂.specMap_comp₁₂]
      congr 2
      ext b
      exact ha b (IntermediateField.le_normalClosure L b.2))
end Crystallinity.PotentialGoodReduction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
noncomputable section
namespace Crystallinity.PotentialGoodReduction
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.GoodReductionCriterion₂

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem exists_goodReduction_of_torsion_fixed (hT : TateModuleUnipotence) (hI : InertLift) (hKol : Kol) (hNT : NeronEtaleOnSmoothModelOfKottwitzCondition) (hSP : SPp) {w : FinitePlace₂ k} (l : Loc D w) {c : D.Z}
    (hdv : IsDivisionOrderCompletion D l.p c) (het : l.EtC c)
    {R K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω] [HenselianLocalRing R]
    [CharZero K] [Finite (ResidueField R)] [IsAlgClosure K Ω] (s₀ : 𝓞 k →+* R) (hov : l.LiesOverPlace₃ s₀)
    (X : AbS K D.g) (ι : D.O →+* End X) (hkt : KottwitzCondition₂ D ((algebraMap R K).comp s₀) X ι)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hl : IsUnit (ℓ : R))
    (h4 : ∀ (σ : Ω ≃ₐ[K] Ω) (x : X.P Ω), ℓ ^ 2 • x = 0 → spm (σ : Ω →+* Ω) ≫ x.1 = x.1) :
    ∃ (Y : AbS R D.g) (gY : X.A ⟶ Y.A), IsBC (algebraMap R K) Y X gY := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  haveI := X.bundle.proper
  obtain ⟨A, ψ, hloc, hψ, hA⟩ := exA (R := R) (K := K) (Ω := Ω)
  letI := galPt X Ω
  have hinf := hKol (X.P Ω) (Ω ≃ₐ[K] Ω) ℓ (2 * D.g) (A.inertiaSubgroupIn K) hℓ.out
    (by have := D.g_pos; omega) (card_torsionBy_prime_pow X ℓ hℓ.out) (unipotent_of_torsion_sq_fixed hT ℓ A ψ hψ X hl h4)
  set S : Set (X.P Ω) := {x : X.P Ω | (∃ n : ℕ, ℓ ^ n • x = 0) ∧ ∀ τ ∈ A.inertiaSubgroupIn K, τ • x = x}
  obtain ⟨B, gB, LB, e, hN, hc, he, hm⟩ :=
    RelativeGroupLaw.exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing
      (R := R) K X.L X.bundle
  replace hc : LB.IsCommutative := hc
  haveI := hN.smooth
  haveI := hN.separated
  haveI := hN.quasiCompact
  let q : X.A ⟶ B := inv e.1 ≫ pullback.fst _ _
  have e2 : inv e.1 ≫ pullback.snd gB (specGenericFibreInclusion R K) = X.f := by
    rw [IsIso.inv_comp_eq, e.2]
  have p : IsPullback q X.f gB (spm (algebraMap R K)) := by
    have := (IsPullback.of_horiz_isIso (fst := inv e.1) (snd := X.f) (g := 𝟙 _)
      ⟨e2.trans (Category.comp_id _).symm⟩).paste_horiz (IsPullback.of_hasPullback gB (specGenericFibreInclusion R K))
    rwa [Category.id_comp] at this
  have had : IsAdditiveOnPoints LB X.L q := by
    intro T t' t x' y' x y hx hy
    let u : SchemeHomOver t' X.f → SchemeHomOver t' (pullback.snd gB (specGenericFibreInclusion R K)) :=
      fun z => ⟨z.1 ≫ inv e.1, by rw [Category.assoc, e2, z.2]⟩
    have hu : ∀ z, NeronModelInfra.schemeHomOverComp (u z) e = z := fun z => Subtype.ext (by simp [u])
    have := hm t' (u x') (u y')
    rw [hu, hu] at this
    rw [← this, ← isAdditiveOnPoints_baseChange LB _ t' t (u x') (u y') x y (hx.trans (Category.assoc _ _ _).symm)
      (hy.trans (Category.assoc _ _ _).symm)]
    exact (Category.assoc _ _ _).trans (congrArg _ (IsIso.hom_inv_id_assoc _ _))
  obtain ⟨act, hact, hq⟩ := neron_act hN LB X p had ι
  obtain ⟨d, hd⟩ := RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing LB
  obtain rfl : d = D.g := by
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := d)
    haveI : SmoothOfRelativeDimension d X.f := MorphismProperty.of_isPullback p hd
    have := (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq X.f d (closedPoint K)
      (X.bundle.connectedFibres _).nonempty).symm.trans (X.dim _)
    exact_mod_cast this
  have ht : spm (algebraMap K Ω) ≫ spm (algebraMap R K) = spm (algebraMap R Ω) := by
    rw [← GoodReductionCriterion₂.specMap_comp₁₂, ← IsScalarTower.algebraMap_eq]
  let β : X.P Ω →+ AdditivePoints LB hc (spm (algebraMap R Ω)) := had.hom hc X.comm p.w _ _ ht
  let gen : AdditivePoints LB hc (spm ψ) →+ AdditivePoints LB hc (spm (algebraMap R Ω)) :=
    AdditivePoints.res LB hc (spm A.subtype) (by rw [← GoodReductionCriterion₂.specMap_comp₁₂, hψ])
  have hgen : Function.Injective gen := fun x y h => by
    haveI : IsDominant (spm A.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical A.subtype).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 A.subtype_injective]; exact bot_le)⟩
    exact Subtype.ext (ext_of_isDominant_of_isSeparated gB (x.2.trans y.2.symm) (spm A.subtype)
      (congrArg Subtype.val h))
  have hex : ∀ x : S, ∃ s : AdditivePoints LB hc (spm ψ), spm A.subtype ≫ s.1 = x.1.1 ≫ q := fun x =>
    extend_pt A hA hI hN p.w ψ hψ x.1.1 x.1.2 fun τ hτ => congrArg Subtype.val (x.2.2 τ hτ)
  choose s hsx using hex
  have hs' : ∀ x : S, gen (s x) = β x.1 := fun x => Subtype.ext (hsx x)
  have hβ : Function.Injective β := fun x y h =>
    Subtype.ext (p.hom_ext (congrArg Subtype.val h) (x.2.trans y.2.symm))
  have tors : ∀ x : S, ∃ n : ℕ, ℓ ^ n • s x = 0 := fun x => by
    obtain ⟨n, hn⟩ := x.2.1
    exact ⟨n, hgen (by rw [map_nsmul, hs', ← map_nsmul, hn, map_zero, map_zero])⟩
  let χ := ResidueField.map ψ
  have hχc : χ.comp (residue R) = (residue A).comp ψ := ResidueField.map_comp_residue ψ
  let sp : AdditivePoints LB hc (spm ψ) →+ AdditivePoints LB hc (spm χ ≫ spm (residue R)) :=
    AdditivePoints.res LB hc (spm (residue A)) (by rw [← GoodReductionCriterion₂.specMap_comp₁₂, ← GoodReductionCriterion₂.specMap_comp₁₂, hχc])
  have hχ : χ.IsIntegral := by
    refine RingHom.IsIntegral.tower_top (residue R) χ ?_
    rw [hχc]
    refine RingHom.IsIntegral.trans _ _ (fun a => ?_) (RingHom.isIntegral_of_surjective _ residue_surjective)
    obtain ⟨P, hP, hP'⟩ := (hA a).1 a.2
    exact ⟨P, hP, A.subtype_injective (by rw [Polynomial.hom_eval₂, hψ, map_zero]; exact hP')⟩
  haveI := A.isAlgClosed_residueField
  have hspi : Function.Injective fun x : S => sp (s x) := fun x y h => by
    obtain ⟨n₁, hn₁⟩ := tors x
    obtain ⟨n₂, hn₂⟩ := tors y
    have t1 : ℓ ^ (n₁ + n₂) • s x = 0 := by
      rw [pow_add, mul_comm, mul_smul, hn₁, smul_zero]
    have t2 : ℓ ^ (n₁ + n₂) • s y = 0 := by
      rw [pow_add, mul_smul, hn₂, smul_zero]
    have h0 : s x = s y := LB.eq_of_isTorsionPoint_of_comp_eq hc (ℓ ^ (n₁ + n₂)) (by rw [Nat.cast_pow]; exact hl.pow _)
      (spm ψ) (s x) (s y) t1 t2 (spm (residue A)) (congrArg Subtype.val h)
    have h5 : β x.1 = β y.1 := (hs' x).symm.trans ((congrArg gen h0).trans (hs' y))
    exact Subtype.ext (hβ h5)
  haveI : Infinite S := hinf.to_subtype
  have hY : AbelianSchemePropertyBundle R gB := by
    refine RelativeGroupLaw.abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_isProper K LB hN
      (AbelianSchemePropertyBundle.of_isPullback X.bundle (g := e.1) (ι := 𝟙 _) ?_) fun G₁ i₁ _ h₁ =>
        isProper_specialFibre_identityComponent hSP l.prime hdv χ hχ gB LB hc act hact ?_ ℓ ?_ (Set.range fun x : S => sp (s x))
          (Set.infinite_range_of_injective hspi) ?_ G₁ i₁ h₁
    · exact IsPullback.of_horiz_isIso ⟨by rw [e.2]; simp⟩
    · exact hNT k D w l c R K (ResidueField A) (χ.comp (residue R)) s₀ X ι B gB LB q act hc p had hact hq
        (fun a ha => by
          show χ (residue R a) = 0
          rw [(residue_eq_zero_iff a).2 ha, map_zero]) hov het hkt
    · have := (hl.map ((residue A).comp ψ)).ne_zero
      rwa [map_natCast] at this
    · rintro _ ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := tors x
      exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩
  let Y : AbS R D.g := ⟨B, gB, LB, hc, hY, fun y =>
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq gB D.g y (hY.connectedFibres y).nonempty⟩
  exact ⟨Y, q, isBaseChange_of_isAdditiveOnPoints (X := Y) p had⟩
end Crystallinity.PotentialGoodReduction
end
end
