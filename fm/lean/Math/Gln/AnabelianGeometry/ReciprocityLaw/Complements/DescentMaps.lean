import Gln.AnabelianGeometry.ReciprocityLaw.Complements.DescentSquares

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.GaloisDescent
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

variable {K L : Type} [Field K] [Field L] [Algebra K L]

variable (K L) in
abbrev baseMap : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))

abbrev galoisMap (s : L ≃ₐ[K] L) : Spec (.of L) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom (s : L →+* L))

theorem galoisMap_baseMap (s : L ≃ₐ[K] L) : galoisMap s ≫ baseMap K L = baseMap K L := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem galoisMap_one : galoisMap (1 : L ≃ₐ[K] L) = 𝟙 _ := Spec.map_id _

theorem galoisMap_mul (s t : L ≃ₐ[K] L) : galoisMap (s * t) = galoisMap s ≫ galoisMap t :=
  Spec.map_comp (CommRingCat.ofHom (t : L →+* L)) (CommRingCat.ofHom (s : L →+* L))

variable (K L) in
theorem fpqc_baseMap :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (baseMap K L) :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

variable {C Z : Over (Spec (.of K))} {C' Z' : Over (Spec (.of L))} {p : C'.left ⟶ C.left}
  {q : Z'.left ⟶ Z.left}

theorem effectiveEpi (hp : IsPullback p C'.hom C.hom (baseMap K L)) : EffectiveEpi p := by
  have : Surjective p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : Flat p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : QuasiCompact p := MorphismProperty.of_isPullback hp.flip inferInstance
  infer_instance

structure IsConjugation (p : C'.left ⟶ C.left) (s : L ≃ₐ[K] L) (c : C'.left ⟶ C'.left) : Prop where
  invariant : c ≫ p = p
  semilinear : c ≫ C'.hom = C'.hom ≫ galoisMap s

theorem exists_isConjugation (hp : IsPullback p C'.hom C.hom (baseMap K L)) (s : L ≃ₐ[K] L) :
    ∃ c, IsConjugation p s c :=
  have h : p ≫ C.hom = (C'.hom ≫ galoisMap s) ≫ baseMap K L := by
    rw [Category.assoc, galoisMap_baseMap, hp.w]
  ⟨_, hp.lift_fst _ _ h, hp.lift_snd _ _ h⟩

variable [FiniteDimensional K L]

variable (K L) in
theorem isFinite_baseMap : IsFinite (baseMap K L) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ‹_›)

theorem isProper (hp : IsPullback p C'.hom C.hom (baseMap K L)) [IsProper C'.hom] :
    IsProper C.hom := by
  have : UniversallyClosed C.hom :=
    MorphismProperty.of_isPullback_of_descendsAlong hp.flip (fpqc_baseMap K L) inferInstance
  have : LocallyOfFiniteType C.hom :=
    MorphismProperty.of_isPullback_of_descendsAlong hp.flip (fpqc_baseMap K L) inferInstance
  have : Surjective p := MorphismProperty.of_isPullback hp.flip inferInstance
  obtain ⟨r, hr⟩ := exists_isProductMap hp.w
  have : IsFinite r := MorphismProperty.of_isPullback (hr.isPullback hp).flip (isFinite_baseMap K L)
  have : IsClosedImmersion (lift (𝟙 C') (𝟙 C')).left :=
    inferInstanceAs (IsClosedImmersion (pullback.diagonal C'.hom))
  have : UniversallyClosed (p ≫ (lift (𝟙 C) (𝟙 C)).left) := by
    rw [← (hr.commutes_lift .id .id).eq]
    infer_instance
  have : UniversallyClosed (pullback.diagonal C.hom) :=
    UniversallyClosed.of_comp_surjective p (lift (𝟙 C) (𝟙 C)).left
  have : IsSeparated C.hom :=
    ⟨.of_isPreimmersion _ (pullback.diagonal C.hom).isClosedMap.isClosed_range⟩
  exact {}

theorem geometricallyIntegral (hp : IsPullback p C'.hom C.hom (baseMap K L))
    [h : GeometricallyIntegral C'.hom] : GeometricallyIntegral C.hom := by
  refine ⟨geometrically_iff_of_commRing.2 fun M _ _ Y f g H => ?_⟩
  let j : L →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  let m := baseMap M (AlgebraicClosure M)
  have hj : m ≫ baseMap K M = Spec.map (CommRingCat.ofHom j.toRingHom) ≫ baseMap K L := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      ((IsScalarTower.algebraMap_eq K M _).symm.trans j.comp_algebraMap.symm)
  have H' := (IsPullback.of_hasPullback g m).paste_horiz H
  rw [hj] at H'
  have : IsIntegral (pullback g m) := h.1 _ _ _ (H'.of_right' hp)
  have : IsSchemeTheoreticallyDominant m := .of_isDominant _
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.fst g m)
  have := (pullback.fst g m).surjective.irreducibleSpace (pullback.fst g m).continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

variable [IsGalois K L]

omit [FiniteDimensional K L] in
theorem exists_galoisMap {M : Type} [Field M] (x y : Spec (.of M) ⟶ Spec (.of L))
    (h : x ≫ baseMap K L = y ≫ baseMap K L) : ∃ s : L ≃ₐ[K] L, x ≫ galoisMap s = y := by
  obtain ⟨x, rfl⟩ := Spec.map_surjective x
  obtain ⟨y, rfl⟩ := Spec.map_surjective y
  simp only [← Spec.map_comp, Spec.map_inj] at h ⊢
  let : Algebra L M := x.hom.toAlgebra
  let : Algebra K M := (x.hom.comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq' rfl
  let f : L →ₐ[K] M := ⟨y.hom, fun a => congr(($h.symm).hom a)⟩
  exact ⟨f.restrictNormal' L, CommRingCat.hom_ext (RingHom.ext (f.restrictNormal_commutes L))⟩

theorem exists_local_galoisMap {T : Scheme} (x y : T ⟶ Spec (.of L))
    (h : x ≫ baseMap K L = y ≫ baseMap K L) (z : T) : ∃ (U : Scheme) (i : U ⟶ T) (s : L ≃ₐ[K] L),
      IsOpenImmersion i ∧ z ∈ Set.range i ∧ i ≫ x ≫ galoisMap s = i ≫ y := by
  have := isFinite_baseMap K L
  have : FormallyUnramified (baseMap K L) := (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).2
    (RingHom.formallyUnramified_algebraMap.2 (.of_isSeparable K L))
  obtain ⟨s, hs⟩ := exists_galoisMap (K := K) (M := T.residueField z) (T.fromSpecResidueField z ≫ x)
    (T.fromSpecResidueField z ≫ y) (congrArg (T.fromSpecResidueField z ≫ ·) h)
  obtain ⟨e, h₁, h₂⟩ := (IsPullback.of_hasPullback (baseMap K L) (baseMap K L)).exists_lift
    (x ≫ galoisMap s) y (by rw [Category.assoc, galoisMap_baseMap, h])
  obtain ⟨w, hw, -⟩ := (IsPullback.of_hasPullback e (pullback.diagonal (baseMap K L))).exists_lift
    (T.fromSpecResidueField z) (T.fromSpecResidueField z ≫ y)
    (pullback.hom_ext (by simpa [h₁] using hs) (by simp [h₂]))
  refine ⟨_, pullback.fst e (pullback.diagonal _), s, inferInstance, ⟨w default, ?_⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hw, Scheme.fromSpecResidueField_apply]
  · simp [← h₁, ← h₂, pullback.condition_assoc]

theorem exists_descent (hp : IsPullback p C'.hom C.hom (baseMap K L)) {g : C'.left ⟶ Z.left}
    (hg : g ≫ Z.hom = C'.hom ≫ baseMap K L) (h : ∀ s, ∃ c, IsConjugation p s c ∧ c ≫ g = g) :
    ∃ f : C ⟶ Z, p ≫ f.left = g := by
  have := effectiveEpi hp
  suffices H : ∀ {T : Scheme} (x y : T ⟶ C'.left), x ≫ p = y ≫ p → x ≫ g = y ≫ g from
    ⟨Over.homMk (EffectiveEpi.desc p g H) (by rw [← cancel_epi p, EffectiveEpi.fac_assoc, hg, hp.w]),
      EffectiveEpi.fac p g H⟩
  intro T x y hxy
  choose U i s hi hz hs using exists_local_galoisMap (K := K) (x ≫ C'.hom) (y ≫ C'.hom)
    (by rw [Category.assoc, Category.assoc, ← hp.w, reassoc_of% hxy])
  refine Scheme.Cover.hom_ext (Scheme.Cover.mkOfCovers T U i (fun z => ⟨z, hz z⟩) hi) _ _
    fun z : T => show i z ≫ x ≫ g = i z ≫ y ≫ g from ?_
  obtain ⟨c, hc, hcg⟩ := h (s z)
  have H : i z ≫ x ≫ c = i z ≫ y :=
    hp.hom_ext (by simp [hc.invariant, hxy]) (by simpa [hc.semilinear] using hs z)
  rw [← reassoc_of% H, hcg]

theorem exists_commutes (hp : IsPullback p C'.hom C.hom (baseMap K L))
    (hq : q ≫ Z.hom = Z'.hom ≫ baseMap K L) {f' : C' ⟶ Z'}
    (h : ∀ s, ∃ c u, IsConjugation p s c ∧ u ≫ q = q ∧ Commutes c u f' f') :
    ∃ f, Commutes p q f' f := by
  refine (exists_descent hp (g := f'.left ≫ q) (by rw [Category.assoc, hq, Over.w_assoc])
    fun s => ?_).imp fun _ => Eq.symm
  obtain ⟨c, u, hc, hu, H⟩ := h s
  exact ⟨c, hc, by rw [← reassoc_of% H.eq, hu]⟩

theorem exists_intertwines (hp : IsPullback p C'.hom C.hom (baseMap K L))
    (hq : q ≫ Z.hom = Z'.hom ≫ baseMap K L) {f' : C' ⊗ C' ⟶ Z'}
    (h : ∀ s, ∃ c u, IsConjugation p s c ∧ u ≫ q = q ∧ Intertwines c u f' f') :
    ∃ f, Intertwines p q f' f := by
  obtain ⟨r, hr⟩ := exists_isProductMap hp.w
  refine (exists_commutes (hr.isPullback hp) hq fun s => ?_).imp fun _ H => ⟨r, hr, H⟩
  obtain ⟨c, u, hc, hu, d, hd, H⟩ := h s
  exact ⟨d, u, ⟨(hr.comp hd).unique (hc.invariant.symm ▸ hr), hd.first.comp_hom hc.semilinear⟩, hu, H⟩

abbrev groupOfPoints {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞] {G : 𝒞} (m : G ⊗ G ⟶ G)
    (e : 𝟙_ 𝒞 ⟶ G) (i : G ⟶ G) (h : ∀ {T : 𝒞} (x : T ⟶ G),
      lift (toUnit T ≫ e) x ≫ m = x ∧ lift x (toUnit T ≫ e) ≫ m = x ∧
      lift (x ≫ i) x ≫ m = toUnit T ≫ e ∧ lift x (x ≫ i) ≫ m = toUnit T ≫ e ∧
      ∀ y z, lift (lift x y ≫ m) z ≫ m = lift x (lift y z ≫ m) ≫ m) : GrpObj G where
  mul := m
  one := e
  inv := i
  one_mul := by
    rw [leftUnitor_hom, ← (h (snd _ G)).1, toUnit_unique (toUnit _) (fst _ G)]
    congr 1
    ext <;> simp
  mul_one := by
    rw [rightUnitor_hom, ← (h (fst G _)).2.1, toUnit_unique (toUnit _) (snd G _)]
    congr 1
    ext <;> simp
  mul_assoc := by
    rw [← Category.id_comp (m ▷ G ≫ m), ← Category.id_comp ((α_ G G G).hom ≫ _),
      show 𝟙 ((G ⊗ G) ⊗ G) = lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)) (snd _ _) by simp,
      lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc]
    exact (h _).2.2.2.2 _ _
  left_inv := by simpa using (h (𝟙 G)).2.2.1
  right_inv := by simpa using (h (𝟙 G)).2.2.2.1

theorem exists_grpObj [GrpObj Z'] (hq : IsPullback q Z'.hom Z.hom (baseMap K L))
    (h : ∀ s, ∃ u, IsConjugation q s u ∧ Intertwines u u μ[Z'] μ[Z']) :
    ∃ _ : GrpObj Z, Intertwines q q μ[Z'] μ[Z] := by
  choose u hu hμ using h
  obtain ⟨m, hm⟩ := exists_intertwines hq hq.w fun s => ⟨_, _, hu s, (hu s).invariant, hμ s⟩
  obtain ⟨i, hi⟩ := exists_commutes hq hq.w fun s =>
    ⟨_, _, hu s, (hu s).invariant, (hμ s).commutes_inv (hu s).semilinear⟩
  obtain ⟨U, v, hv⟩ := exists_baseChange (baseMap K L) (𝟙_ _)
  obtain ⟨e, he⟩ := exists_commutes (f' := 1) hv hq.w fun s => (exists_isConjugation hv s).imp
    fun c hc => ⟨_, hc, (hu s).invariant, (hμ s).commutes_one (hu s).semilinear hc.semilinear⟩
  refine ⟨groupOfPoints m e i fun {T} x => ?_, hm⟩
  obtain ⟨T', t, ht⟩ := exists_baseChange (baseMap K L) T
  have := effectiveEpi ht
  have mul {x y : T ⟶ Z} {x' y'} (hx : Commutes t q x' x) (hy : Commutes t q y' y) :
    Commutes t q (x' * y') (lift x y ≫ m) := hm.commutes hx hy
  obtain ⟨x', hx⟩ := Commutes.exists_left hq ht.w x
  obtain ⟨w, hw⟩ := Commutes.exists_left hv ht.w (toUnit T)
  have h₁ := hw.comp he
  have h₂ := hx.comp hi
  rw [MonObj.comp_one] at h₁
  rw [GrpObj.comp_inv, Category.comp_id] at h₂
  refine ⟨(mul h₁ hx).unique_right (by rwa [_root_.one_mul]),
    (mul hx h₁).unique_right (by rwa [_root_.mul_one]),
    (mul h₂ hx).unique_right (by rwa [inv_mul_cancel]),
    (mul hx h₂).unique_right (by rwa [mul_inv_cancel]), fun y z => ?_⟩
  obtain ⟨y', hy⟩ := Commutes.exists_left hq ht.w y
  obtain ⟨z', hz⟩ := Commutes.exists_left hq ht.w z
  exact (mul (mul hx hy) hz).unique_right (_root_.mul_assoc x' y' z' ▸ mul hx (mul hy hz))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.GaloisDescent
