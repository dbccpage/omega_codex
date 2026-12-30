import Gln.AnabelianGeometry.TeichmullerForms.Complements.RationalCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Parameters
open CategoryTheory Limits AlgebraicGeometry AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Model AnabelianReciprocityLaw.Complements
open AnabelianReciprocityLaw.Layers.Constants (compositum toCompositum)

variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : SmoothCurve K} {C' : SmoothCurve L}

theorem exists_coordinates {Z : Scheme.{0}} (f : Z ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    {p : Spec (.of L) ⟶ Z} (hp : p ≫ f = specMap (algebraMap K L)) :
    ∃ s : Set L, s.Finite ∧ ∀ E : IntermediateField K L, s ⊆ E →
      ∃ y, y ≫ f = specMap (algebraMap K E) ∧ specMap (algebraMap E L) ≫ y = p := by
  obtain ⟨R, _, u, _, hu⟩ : ∃ (R : Type) (_ : CommRing R) (u : Spec (.of R) ⟶ Z),
      IsOpenImmersion u ∧ centre p ∈ Set.range u :=
    let ⟨R, u, h, hu, _⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := centre p) (U := ⊤) trivial
    ⟨R, _, u, h, hu⟩
  obtain ⟨l, rfl⟩ := exists_lift_of_centre_mem u hu
  obtain ⟨φ, rfl⟩ := exists_specMap l
  obtain ⟨ι, hι⟩ := exists_specMap (u ≫ f)
  let := ι.toAlgebra
  have : LocallyOfFiniteType (specMap ι) := hι ▸ inferInstance
  obtain ⟨s, hs⟩ : Algebra.FiniteType K R := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  rw [Category.assoc, ← hι, specMap_comp, specMap_inj] at hp
  refine ⟨φ '' s, s.finite_toSet.image φ, fun E hE => ?_⟩
  let φ' : R →ₐ[K] L := ⟨φ, fun a => congr($hp a)⟩
  have h (a : R) : φ a ∈ E := Algebra.adjoin_le (S := E.toSubalgebra.comap φ')
    (s := s) (fun b hb => hE ⟨b, hb, rfl⟩) (hs.ge trivial)
  refine ⟨specMap (φ.codRestrict E h) ≫ u, ?_, specMap_comp_assoc ..⟩
  rw [Category.assoc, ← hι, specMap_comp, specMap_inj]
  exact RingHom.ext fun a => Subtype.ext (RingHom.congr_fun hp a)

variable (C L) in
theorem exists_isPullback : ∃ π, IsPullback π (baseChange C L).X.hom C.X.hom (specMap (algebraMap K L)) :=
  ⟨_, .of_hasPullback C.X.hom _⟩

theorem exists_completion {π} (H : IsPullback π C'.X.hom C.X.hom (specMap (algebraMap K L)))
    (P : C.Completion) : ∃ (P' : C'.Completion) (π' : _),
      IsPullback π' P'.curve.X.hom P.curve.X.hom (specMap (algebraMap K L)) ∧
      IsPullback π P'.j.left P.j.left π' := by
  obtain ⟨π', H'⟩ := exists_isPullback L P.curve
  obtain ⟨j, hj, hL⟩ := H'.exists_lift (π ≫ P.j.left) C'.X.hom (by rw [Category.assoc, Over.w, H.w])
  have h : IsPullback π j P.j.left π' := .of_bot (by rwa [hL, Over.w]) hj.symm H'
  exact ⟨{
    curve := baseChange P.curve L
    j := Over.homMk j hL
    isProper := MorphismProperty.of_isPullback (P := @IsProper) H' P.isProper
    isOpenImmersion := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h P.isOpenImmersion }, π', H', h⟩

theorem bijOn_boundary_of_isPullback {P : C.Completion} {P' : C'.Completion} {π π'}
    (H : IsPullback π' P'.curve.X.hom P.curve.X.hom (specMap (algebraMap K L)))
    (h : IsPullback π P'.j.left P.j.left π')
    (i : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of (AlgebraicClosure L))) [IsIso i]
    (hi : i ≫ specMap (algebraMap L _) ≫ specMap (algebraMap K L) = specMap (algebraMap K _)) :
    Set.BijOn (i ≫ · ≫ π') (boundary P') (boundary P) := by
  refine ⟨fun p hp => ⟨?_, fun ⟨l, hl⟩ => hp.2 ?_⟩,
    fun p hp q hq e => H.hom_ext ((cancel_epi i).1 e) (hp.1.trans hq.1.symm), fun p hp => ?_⟩
  · simp only [Category.assoc, H.w, reassoc_of% hp.1, hi]
  · exact (h.exists_lift (inv i ≫ l) p (by simp [hl])).imp fun _ => And.right
  · obtain ⟨q, hq, hL⟩ := H.exists_lift (inv i ≫ p) (specMap (algebraMap L _)) (by simp [hp.1, hi])
    exact ⟨q, ⟨hL, fun ⟨l, hl⟩ => hp.2 ⟨i ≫ l ≫ π, by simp [h.w, reassoc_of% hl, hq]⟩⟩, by simp [hq]⟩

variable [CharZero K]

theorem genus_eq_of_isPullback [Algebra.IsAlgebraic K L] [IsProper C.X.hom] [IsProper C'.X.hom] {π}
    (H : IsPullback π C'.X.hom C.X.hom (specMap (algebraMap K L))) : SectionsAndComplements.genus C'.X = SectionsAndComplements.genus C.X := by
  obtain ⟨D, ⟨⟨η, hη, _, _, -⟩⟩⟩ := fieldOfCurve K C.X C.isSmoothCurve
  obtain ⟨M, _, _, _, _, _, _, _⟩ : ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : Algebra L M)
      (_ : Algebra D.F M) (_ : IsScalarTower K L M) (_ : IsScalarTower K D.F M), Algebra.IsPushout K L D.F M := by
    let ι : L →ₐ[K] D.Ω := IsAlgClosed.lift
    let := ι.toAlgebra
    have := IsScalarTower.of_algHom ι
    let := (toCompositum D L).toAlgebra
    have : IsScalarTower K D.F (compositum D L) := .of_algebraMap_eq fun _ => rfl
    exact ⟨compositum D L, _, _, _, _, _, _, isPushout_compositum D L rfl⟩
  have H' : IsPullback (specMap (algebraMap D.F M)) (specMap (algebraMap L M)) (η ≫ C.X.hom)
      (specMap (algebraMap K L)) :=
    hη ▸ (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout K L D.F M)).flip
  obtain ⟨ζ, hπ, hL⟩ := H.exists_lift (specMap (algebraMap D.F M) ≫ η) (specMap (algebraMap L M)) H'.w
  have hζ : IsPullback (specMap (algebraMap D.F M)) ζ η π := .of_bot (hL ▸ H') hπ.symm H
  have := MorphismProperty.of_isPullback (P := @IsPreimmersion) hζ ‹_›
  have := MorphismProperty.of_isPullback (P := @UniversallyOpen) H.flip inferInstance
  have : IsDominant ζ := by
    refine ⟨Dense.mono ?_ (Dense.preimage η.denseRange π.isOpenMap)⟩
    rintro z ⟨y, hy⟩
    exact (Scheme.exists_preimage_of_isPullback hζ y z hy).imp fun _ => And.right
  have := Algebra.charZero_of_charZero K L
  obtain ⟨G, -⟩ := Compare.exists_generic C.isSmoothCurve η hη
  obtain ⟨G', -⟩ := Compare.exists_generic C'.isSmoothCurve ζ hL
  rw [Genus.genus_eq_baseChange L M G, Genus.genus_eq_functionField G']

theorem exists_addsRationalPoints {P : C.Completion} {g n : ℕ} (hP : P.HasType g n) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (P' : (baseChange C L).Completion), P'.HasType g n ∧ AddsRationalPoints P' := by
  rw [hasType_iff_boundary] at hP
  obtain ⟨L, _, hL⟩ : ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      ∀ p ∈ boundary P, ∃ y, y ≫ P.curve.X.hom = specMap (algebraMap K L) ∧ specMap (algebraMap L _) ≫ y = p := by
    have := (Set.finite_of_encard_eq_coe hP.2).to_subtype
    choose s hs h using fun p : boundary P => exists_coordinates P.curve.X.hom p.2.1
    have := (Set.finite_iUnion hs).to_subtype
    exact ⟨.adjoin K (⋃ p, s p), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
      fun p hp => h ⟨p, hp⟩ _ ((Set.subset_iUnion s _).trans (IntermediateField.subset_adjoin _ _))⟩
  obtain ⟨i, _, hi⟩ : ∃ i, IsIso i ∧
      i ≫ specMap (algebraMap L (AlgebraicClosure L)) = specMap (algebraMap L (AlgebraicClosure K)) :=
    have : IsAlgClosure L (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
    let j := IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure K)
    ⟨Spec.map j.toRingEquiv.toCommRingCatIso.hom, inferInstance,
      (specMap_comp _ _).trans (congrArg specMap (RingHom.ext j.commutes))⟩
  obtain ⟨_, H⟩ := exists_isPullback L C
  obtain ⟨P', π, H, h⟩ := exists_completion H P
  have b := bijOn_boundary_of_isPullback H h i (by rw [reassoc_of% hi, specMap_comp]; rfl)
  refine ⟨L, _, _, ‹_›, P', (hasType_iff_boundary P').2 ⟨(genus_eq_of_isPullback H).trans hP.1,
    (Set.encard_congr b.equiv).trans hP.2⟩, (addsRationalPoints_iff P').2 fun p hp => ?_⟩
  obtain ⟨y, hy, e⟩ := hL _ (b.1 hp)
  obtain ⟨z, rfl, hz⟩ := H.exists_lift y (𝟙 _) (by rw [hy, Category.id_comp])
  refine ⟨z, hz, H.hom_ext ?_ (by rw [Category.assoc, hz, hp.1, Category.comp_id])⟩
  rwa [← cancel_epi i, Category.assoc, reassoc_of% hi]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Parameters
