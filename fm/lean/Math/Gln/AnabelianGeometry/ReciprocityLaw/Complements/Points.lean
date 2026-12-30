import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Curves
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Values
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.HomologyField

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Points
open CategoryTheory Limits AlgebraicGeometry IsLocalRing Schemes Schemes.Model Schemes.Cusps
open ProPGrothendieck.FW (Pl Fn)

section curve
variable {k F : Type} [Field k] [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (η : Spec (.of F) ⟶ X)
  [IsPreimmersion η] [IsDominant η]
include f

theorem exists_localRing (x : X) : ∃ (v : ValuationSubring F) (c : Spec (.of v) ⟶ X),
    specMap v.subtype ≫ c = η ∧ Mono c ∧ ∀ {R : CommRingCat} [IsLocalRing R] (g : Spec R ⟶ X),
      g (closedPoint R) = x → ∃ φ : .of v ⟶ R, IsLocalHom φ.hom ∧ Spec.map φ ≫ c = g := by
  obtain ⟨v, e, he⟩ := Curves.exists_stalk_iso f η x
  refine ⟨v, _, he, inferInstance, ?_⟩
  rintro R _ g rfl
  have := isLocalHom_of_isIso e.inv
  refine ⟨e.inv ≫ Scheme.stalkClosedPointTo g,
    RingHom.isLocalHom_comp (Scheme.stalkClosedPointTo g).hom e.inv.hom, ?_⟩
  rw [← Spec.map_comp_assoc, e.hom_inv_id_assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

theorem eq_of_isCentre {w w' : ValuationSubring F} {x : X} (hw : IsCentre η w x)
    (hw' : IsCentre η w' x) : w = w' := by
  obtain ⟨v, c, hc, _, H⟩ := exists_localRing f η x
  suffices h : ∀ w, IsCentre η w x → w = v from (h w hw).trans (h w' hw').symm
  rintro w ⟨g, hg, hx⟩
  obtain ⟨φ, hφ, rfl⟩ := H g hx
  rw [← hc, ← Spec.map_comp_assoc, cancel_mono, Spec.map_inj] at hg
  have h (a : v) : (φ.hom a).1 = a.1 := congr(($hg).hom a)
  refine le_antisymm (fun z hz ↦ ?_) fun z hz ↦ Set.mem_of_eq_of_mem (h ⟨z, hz⟩).symm (φ.hom _).2
  obtain rfl | h0 := eq_or_ne z 0
  · exact v.zero_mem
  refine (v.mem_or_inv_mem z).elim id fun hi ↦ ?_
  obtain ⟨b, hb⟩ := (hφ.1 ⟨_, hi⟩ (isUnit_iff_exists_inv.2 ⟨⟨z, hz⟩,
    Subtype.ext ((congrArg (· * z) (h _)).trans (inv_mul_cancel₀ h0))⟩)).exists_right_inv
  exact Set.mem_of_eq_of_mem ((inv_mul_eq_one₀ h0).1 (congrArg Subtype.val hb)) b.2

variable [Algebra k F] [IsProper f] (hη : η ≫ f = specMap (algebraMap k F))
include hη

theorem exists_equiv_points [IsAlgClosed k] (hF : Fn k F) :
    ∃ e : Pl k F ≃ {p : Spec (.of k) ⟶ X // p ≫ f = 𝟙 _}, ∀ W, IsCentre η W.1 (centre (e W).1) := by
  have := Curves.isSeparated f
  have (v : ValuationSubring F) := isDominant_specMap v.subtype_injective
  have key {v : ValuationSubring F} (hv : ∀ a, algebraMap k F a ∈ v) {c}
      (hc : specMap v.subtype ≫ c = η) (r : v →+* k) :
      (specMap r ≫ c) ≫ f = 𝟙 _ ↔ ∀ a, r ⟨_, hv a⟩ = a := by
    have h : c ≫ f = specMap ((algebraMap k F).codRestrict v hv) :=
      ext_of_isDominant (specMap v.subtype) (by rw [reassoc_of% hc, hη, specMap_comp]; rfl)
    rw [Category.assoc, h, specMap_comp, ← Spec.map_id]
    exact (specMap_inj (ψ := .id k)).trans RingHom.ext_iff
  choose r hr using Jacobians.exists_residueMap hF
  choose c hc using fun W : Pl k F ↦ Curves.hasCentre_of_isProper hη W.2.1
  have H (W : Pl k F) : IsCentre η W.1 (centre (specMap (r W) ≫ c W)) :=
    have := IsLocalHom.of_surjective (r W) fun a ↦ ⟨_, hr W a⟩
    ⟨c W, hc W, congrArg (c W) (comap_closedPoint (r W)).symm⟩
  refine ⟨.ofBijective (fun W ↦ ⟨_, (key W.2.1 (hc W) (r W)).2 (hr W)⟩) ⟨fun W W' h ↦ ?_, ?_⟩, H⟩
  · refine Subtype.ext (eq_of_isCentre f η (H W) ?_)
    rw [Subtype.mk.inj h]
    exact H W'
  rintro ⟨p, hp⟩
  obtain ⟨v, d, hd, -, h⟩ := exists_localRing f η (centre p)
  obtain ⟨φ, -, rfl⟩ := h p rfl
  have hv := Curves.algebraMap_mem hη ⟨d, hd⟩
  have hφ := (key hv hd φ.hom).1 hp
  let W : Pl k F := ⟨v, hv, fun ht ↦ by
    let s : F →ₐ[k] k := ⟨φ.hom.comp ((RingHom.id F).codRestrict v fun _ ↦ ht.ge trivial), hφ⟩
    simpa [hF.2, trdeg_eq_zero] using trdeg_le_of_injective s s.injective⟩
  exact ⟨W, Subtype.ext (congrArg₂ (specMap · ≫ ·) (Jacobians.residueMap_unique (hr W) hφ)
    (ext_of_isDominant (specMap W.1.subtype) ((hc W).trans hd.symm)))⟩

theorem exists_equiv_geometricPoints (κ M : Type) [Field κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field M] [Algebra k M] [Algebra F M] [Algebra κ M] [IsScalarTower k F M] [IsScalarTower k κ M]
    [Algebra.IsPushout k F κ M] (hM : Fn κ M) :
    ∃ e : Pl κ M ≃ {p // p ≫ f = specMap (algebraMap k (AlgebraicClosure k))},
      ∀ W, IsCentre (specMap (algebraMap F M) ≫ η) W.1 (centre (e W).1) := by
  have := IsAlgClosure.isAlgClosed k (K := κ)
  obtain ⟨Z, p, q, H⟩ : ∃ (Z : Scheme) (p : Z ⟶ X) (q : _),
      IsPullback p q f (specMap (algebraMap k κ)) := ⟨_, _, _, .of_hasPullback _ _⟩
  have H' : IsPullback (specMap (algebraMap F M)) (specMap (algebraMap κ M)) (η ≫ f)
      (specMap (algebraMap k κ)) :=
    hη ▸ isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout k F κ M)
  obtain ⟨ζ, hp, hq⟩ := H.exists_lift (specMap (algebraMap F M) ≫ η) (specMap (algebraMap κ M)) H'.w
  have hζ : IsPullback (specMap (algebraMap F M)) ζ η p := .of_bot (hq ▸ H') hp.symm H
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} 1
  have := MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H ‹_›
  have := MorphismProperty.of_isPullback (P := @GeometricallyConnected) H ‹_›
  have := MorphismProperty.of_isPullback (P := @IsProper) H ‹_›
  have := MorphismProperty.of_isPullback (P := @IsPreimmersion) hζ ‹_›
  have := MorphismProperty.of_isPullback (P := @UniversallyOpen) H.flip inferInstance
  have : IsDominant ζ := by
    refine ⟨Dense.mono ?_ (Dense.preimage η.denseRange p.isOpenMap)⟩
    rintro z ⟨y, hy⟩
    exact (Scheme.exists_preimage_of_isPullback hζ y z hy).imp fun _ ↦ And.right
  obtain ⟨e, he⟩ := exists_equiv_points q ζ hq hM
  obtain ⟨i, _, hi⟩ : ∃ i, IsIso i ∧
      i ≫ specMap (algebraMap k κ) = specMap (algebraMap k (AlgebraicClosure k)) :=
    let j := IsAlgClosure.equiv k κ (AlgebraicClosure k)
    ⟨Spec.map j.toRingEquiv.toCommRingCatIso.hom, inferInstance,
      (specMap_comp _ _).trans (congrArg specMap (RingHom.ext j.commutes))⟩
  refine ⟨e.trans (.ofBijective (fun s ↦ ⟨i ≫ s.1 ≫ p, ?_⟩) ⟨fun s t h ↦ ?_, fun x ↦ ?_⟩), fun W ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, H.w, reassoc_of% s.2, hi]
  · exact Subtype.ext (H.hom_ext ((cancel_epi i).1 (Subtype.mk.inj h)) (s.2.trans t.2.symm))
  · obtain ⟨s, hs, hs'⟩ := H.exists_lift (inv i ≫ x.1) (𝟙 _) (by simp [x.2, hi])
    exact ⟨⟨s, hs'⟩, Subtype.ext (by simp [hs])⟩
  · obtain ⟨g, hg, hx⟩ := he W
    exact ⟨g ≫ p, by rw [reassoc_of% hg, hp],
      congrArg p (hx.trans (congrArg (e W).1 (Subsingleton.elim _ _)))⟩

end curve

variable {k : Type} [Field k] [CharZero k] {C : SmoothCurve k} {D : FieldCurve k} {κ M : Type}
  [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Field M] [Algebra k M] [Algebra D.F M] [Algebra κ M]
  [IsScalarTower k D.F M] [IsScalarTower k κ M]

open TensorProduct in
theorem isPushout (h : IntermediateField.adjoin κ (Set.range (algebraMap D.F M)) = ⊤) :
    Algebra.IsPushout k D.F κ M := by
  have := isDomain_tensorProduct D.constants κ
  have hF : IsField (D.F ⊗[k] κ) := isField_of_isIntegral_of_isField' (Field.toIsField D.F)
  let φ : D.F ⊗[k] κ →ₐ[D.F] M :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom k κ M) fun _ _ ↦ .all _ _
  have hφ : Function.Bijective φ := by
    let _ := hF.toField
    refine ⟨φ.toRingHom.injective, fun z ↦ IntermediateField.adjoin_le_subfield κ _
      (K := φ.toRingHom.fieldRange) ?_ ?_ (h.ge IntermediateField.mem_top)⟩ <;> rintro _ ⟨a, rfl⟩
    exacts [⟨1 ⊗ₜ a, by simp [φ]⟩, ⟨_, φ.commutes a⟩]
  exact ⟨.of_equiv (.ofBijective φ.toLinearMap hφ) fun a ↦ show φ _ = _ by simp [φ]⟩

theorem encard_compl_range_of_isPushout [Algebra.IsPushout k D.F κ M] (hM : Fn κ M)
    (P : C.Completion) (G : GenericPoint C.X D) :
    (Set.range fun x : SectionsAndComplements.GeomPoint C.X ↦ x ≫ P.j)ᶜ.encard =
      {W : Pl κ M | W.1.comap (algebraMap D.F M) ∈ D.cusps}.encard := by
  obtain ⟨⟨_, hη, h₁, h₂, _⟩, rfl⟩ := (curvesOver k).generic C P D G
  obtain ⟨e, he⟩ := exists_equiv_geometricPoints P.curve.X.hom (G.η ≫ P.j.left) hη κ M hM
  let e' : {p // p ≫ P.curve.X.hom = specMap (algebraMap k (AlgebraicClosure k))} ≃
      SectionsAndComplements.GeomPoint P.curve.X :=
    { toFun p := Over.homMk p.1 p.2, invFun x := ⟨x.left, Over.w x⟩ }
  have h (p) : e' p ∈ Set.range (fun x : SectionsAndComplements.GeomPoint C.X ↦ x ≫ P.j) ↔
      centre p.1 ∈ Set.range P.j.left := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨centre (T := AlgebraicClosure k) x.left,
      congrArg (fun y ↦ centre (e'.symm y).1) hx⟩, fun h ↦ ?_⟩
    obtain ⟨l, hl⟩ := exists_lift_of_centre_mem _ h
    have : l ≫ C.X.hom = specMap (algebraMap k _) := by rw [← Over.w P.j, reassoc_of% hl, p.2]
    exact ⟨Over.homMk l this, Over.OverMorphism.ext hl⟩
  have : Algebra.IsAlgebraic D.F M := (Algebra.IsPushout.equiv k D.F κ M).isAlgebraic
  refine (Set.encard_congr ((e.trans e').subtypeEquiv fun W ↦ iff_not_comm.1 ?_)).symm
  refine (h (e W)).trans (.trans (.trans ?_ (hasCentre_specMap_comp _ G.η W.1))
    (G.notMem_cusps (W.1.comap (algebraMap D.F M)) (fun ht ↦ W.2.2 ?_) fun c ↦ ?_).symm)
  · refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨centre g,
      IsCentre.unique P.curve.X.hom ⟨g ≫ P.j.left, by rw [reassoc_of% hg], rfl⟩ (he W)⟩⟩
    obtain ⟨g, hg, hx⟩ := he W
    obtain ⟨l, rfl⟩ := exists_lift_of_centre_mem P.j.left (hx ▸ h)
    exact ⟨l, (cancel_mono P.j.left).1 (by simpa only [Category.assoc] using hg)⟩
  · exact top_unique fun z _ ↦ Layers.Places.mem_of_isAlgebraic (F := D.F) (V := W.1)
      (fun a ↦ ht.ge (ValuationSubring.mem_top a)) (Algebra.IsAlgebraic.isAlgebraic z)
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k κ M]
    exact W.2.1 _

open IntermediateField in
theorem encard_compl_range [Algebra κ D.Ω] [IsScalarTower k κ D.Ω] (P : C.Completion)
    (G : GenericPoint C.X D) {E : IntermediateField κ D.Ω} (hE : E = adjoin κ D.F) (i : D.F →+* E)
    (hi : ∀ x, (i x).1 = x.1) : (Set.range fun x : SectionsAndComplements.GeomPoint C.X ↦ x ≫ P.j)ᶜ.encard =
      {W : Pl κ E | W.1.comap i ∈ D.cusps}.encard := by
  obtain ⟨J, hJ, hF⟩ : ∃ J : Finset E, adjoin κ (J : Set E) = ⊤ ∧ ∀ z ∈ J, z.1 ∈ D.F :=
    hE ▸ Reduction.Homology.exists_generators D
  let _ := i.toAlgebra
  have : IsScalarTower k D.F E := .of_algebraMap_eq fun c ↦ Subtype.ext (hi (algebraMap k _ c)).symm
  have : Algebra.IsPushout k D.F κ E := isPushout <| top_unique <| hJ.ge.trans <|
    adjoin.mono _ _ _ fun z hz ↦ ⟨⟨z, hF z hz⟩, Subtype.ext (hi _)⟩
  exact encard_compl_range_of_isPushout
    ⟨⟨J, hJ⟩, Reduction.Homology.trdeg_eq_one D fun _ hx ↦ hE.ge (subset_adjoin κ _ hx)⟩ P G

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Points
