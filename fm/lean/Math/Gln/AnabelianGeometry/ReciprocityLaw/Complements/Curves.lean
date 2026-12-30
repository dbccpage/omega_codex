import Gln.AnabelianGeometry.ReciprocityLaw.Complements.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.CurveOfField
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.FieldOfCurve

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory Limits AlgebraicGeometry IsLocalRing Schemes Schemes.Model Schemes.Cusps

namespace Curves
variable {k F : Type} [Field k] [Field F] {X Z : Scheme.{0}} (f : X ⟶ Spec (.of k))
  (η : Spec (.of F) ⟶ X)

theorem isSeparated [IsSeparated f] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

section centres
variable {f η} [Algebra k F] (hη : η ≫ f = specMap (algebraMap k F)) {v : ValuationSubring F}
include hη

theorem algebraMap_mem (h : HasCentre η v) : ∀ c, algebraMap k F c ∈ v :=
  (hasCentre_specMap (CommRingCat.ofHom (algebraMap k F)) v).1 (by simpa only [hη] using h.comp f)

theorem hasCentre_of_isProper [IsProper f] (hv : ∀ c, algebraMap k F c ∈ v) : HasCentre η v := by
  have h : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  obtain ⟨g, hg, -⟩ := h.1
    { R := v, K := F, i₁ := η, i₂ := specMap ((algebraMap k F).codRestrict v hv)
      commSq := ⟨by rw [hη, specMap_comp]; rfl⟩ }
  exact ⟨g, hg⟩

end centres

theorem exists_of_locally [IsReduced X] [IsDominant η] [Z.IsSeparated] (β : Spec (.of F) ⟶ Z)
    (h : ∀ x : X, ∃ (U : X.Opens) (ζ : Spec (.of F) ⟶ U) (g : U.toScheme ⟶ Z),
      x ∈ U ∧ ζ ≫ U.ι = η ∧ ζ ≫ g = β) : ∃ g, η ≫ g = β := by
  choose U ζ g hx hζ hg using h
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X (U ·) (U · |>.ι) fun x ↦ ⟨x, ⟨x, hx x⟩, rfl⟩
  have H (x y) : pullback.fst (U x).ι (U y).ι ≫ g x = pullback.snd _ _ ≫ g y := by
    let l := pullback.lift (ζ x) (ζ y) ((hζ x).trans (hζ y).symm)
    have : IsDominant (l ≫ pullback.fst _ _ ≫ (U x).ι) := by rwa [pullback.lift_fst_assoc, hζ]
    have := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst _ _ ≫ (U x).ι)
    have := isReduced_of_isOpenImmersion (pullback.fst (U x).ι (U y).ι ≫ (U x).ι)
    exact ext_of_isDominant l (by rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hg, hg])
  obtain ⟨G, hG⟩ : ∃ G, ∀ x, (U x).ι ≫ G = g x := ⟨_, 𝒰.ι_glueMorphisms g H⟩
  exact ⟨G, by rw [← hζ (centre η), Category.assoc, hG, hg]⟩

section smooth
variable [hs : SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
include f

theorem isIntegral : IsIntegral X :=
  have : SmoothOfRelativeDimension 1 (Over.mk f).hom := hs
  have : ConnectedSpace (Over.mk f).left := GeometricallyConnected.connectedSpace_of_subsingleton f
  SectionsAndComplements.SchemesToFields.isIntegral_of_smooth (X := .mk f)

variable [IsPreimmersion η] [IsDominant η]

theorem exists_stalk_iso (x : X) : ∃ (v : ValuationSubring F) (e : X.presheaf.stalk x ≅ .of v),
    specMap v.subtype ≫ Spec.map e.hom ≫ X.fromSpecStalk x = η := by
  have := isIntegral f
  have : SmoothOfRelativeDimension 1 (Over.mk f).hom := hs
  have : IsPrincipalIdealRing (X.presheaf.stalk x) := (SectionsAndComplements.SchemesToFields.stalk_of_smooth (X := .mk f) x).2
  obtain ⟨e, he⟩ := Compare.exists_functionField_equiv η
  let φ := e.toRingHom.comp (algebraMap (X.presheaf.stalk x) X.functionField)
  let v : ValuationSubring F := .ofSubring φ.range <| e.surjective.forall.2 fun z ↦
    (ValuationRing.isInteger_or_isInteger (X.presheaf.stalk x) z).imp
      (fun ⟨a, h⟩ ↦ ⟨a, congrArg e h⟩) fun ⟨a, h⟩ ↦ ⟨a, (congrArg e h).trans (map_inv₀ e z)⟩
  let i : X.presheaf.stalk x ≃+* v := .ofBijective (φ.codRestrict v fun a ↦ ⟨a, rfl⟩)
    ⟨fun a b h ↦ IsFractionRing.injective _ X.functionField (e.injective (congrArg Subtype.val h)),
      fun ⟨_, a, h⟩ ↦ ⟨a, Subtype.ext h⟩⟩
  obtain ⟨i', e', hi, he⟩ : ∃ (i' : X.presheaf.stalk x ≅ .of v) (e' : _), i'.hom ≫
      CommRingCat.ofHom v.subtype = X.presheaf.stalkSpecializes (genericPoint_specializes x) ≫ e' ∧
      Spec.map e' ≫ X.fromSpecStalk (genericPoint X) = η :=
    ⟨i.toCommRingCatIso, CommRingCat.ofHom e.toRingHom, rfl, he⟩
  refine ⟨v, i', ?_⟩
  rw [← Spec.map_comp_assoc, hi, Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact he

theorem exists_extension (s : Z ⟶ Spec (.of k)) [IsSeparated s] [LocallyOfFiniteType s]
    (β : Spec (.of F) ⟶ Z) (hβ : β ≫ s = η ≫ f) (h : ∀ v, HasCentre η v → HasCentre β v) :
    ∃ g, η ≫ g = β ∧ g ≫ s = f := by
  have := isIntegral f
  have := isSeparated s
  refine (exists_of_locally η β fun x ↦ ?_).imp fun g hg ↦
    ⟨hg, ext_of_isDominant η (by rw [reassoc_of% hg, hβ])⟩
  obtain ⟨v, e, he⟩ := exists_stalk_iso f η x
  obtain ⟨c, hc⟩ := h v ⟨_, he⟩
  have := isDominant_specMap v.subtype_injective
  obtain ⟨U, hx, g, hg, -⟩ := spread_out_of_isGermInjective' f s (inv (Spec.map e.hom) ≫ c) <| by
    rw [Category.assoc, IsIso.inv_comp_eq]
    exact ext_of_isDominant (specMap v.subtype) (by rw [reassoc_of% hc, reassoc_of% he, hβ])
  refine ⟨U, specMap v.subtype ≫ Spec.map e.hom ≫ U.fromSpecStalkOfMem x hx, g, hx, ?_, ?_⟩
  · simpa using he
  · rw [Category.assoc, Category.assoc, ← hg, IsIso.hom_inv_id_assoc, hc]

end smooth

variable {C C' : SmoothCurve k} {D D' : FieldCurve k}

theorem nonempty_iso (η : Spec (.of F) ⟶ C.X.left) (η' : Spec (.of F) ⟶ C'.X.left)
    [IsPreimmersion η] [IsDominant η] [IsPreimmersion η'] [IsDominant η']
    (hη : η ≫ C.X.hom = η' ≫ C'.X.hom) (h : ∀ v, HasCentre η v ↔ HasCentre η' v) :
    Nonempty (C.X ≅ C'.X) := by
  have (C : SmoothCurve k) := SmoothOfRelativeDimension.smooth 1 C.X.hom
  have (C : SmoothCurve k) := isIntegral C.X.hom
  have (C : SmoothCurve k) := isSeparated C.X.hom
  obtain ⟨g, hg, hs⟩ := exists_extension C.X.hom η C'.X.hom η' hη.symm fun v ↦ (h v).1
  obtain ⟨g', hg', -⟩ := exists_extension C'.X.hom η' C.X.hom η hη fun v ↦ (h v).2
  exact ⟨Over.isoMk ⟨g, g', ext_of_isDominant η (by rw [reassoc_of% hg, hg', Category.comp_id]),
    ext_of_isDominant η' (by rw [reassoc_of% hg', hg, Category.comp_id])⟩ hs⟩

theorem nonempty_iso_of_matchesCusps (e : D.F ≃ₐ[k] D'.F) (G : GenericPoint C.X D)
    (G' : GenericPoint C'.X D') (h : MatchesCusps e) : Nonempty (C.X ≅ C'.X) := by
  obtain ⟨η, hη, _, _, H⟩ := G
  obtain ⟨η', hη', _, _, H'⟩ := G'
  have : IsIso (CommRingCat.ofHom (e : D.F →+* D'.F)) := e.toRingEquiv.toCommRingCatIso.isIso_hom
  have he : (specMap (e : D.F →+* D'.F) ≫ η) ≫ C.X.hom = specMap (algebraMap k D'.F) := by
    rw [Category.assoc, hη, specMap_comp]
    exact congrArg specMap (RingHom.ext e.commutes)
  refine nonempty_iso (specMap (e : D.F →+* D'.F) ≫ η) η' (he.trans hη'.symm) fun v ↦ ?_
  obtain rfl | hv := eq_or_ne v ⊤
  · exact iff_of_true (hasCentre_top _) (hasCentre_top _)
  by_cases hk : ∀ c, algebraMap k D'.F c ∈ v
  · rw [hasCentre_specMap_comp]
    refine (H _ (fun ht ↦ hv (top_unique ?_)) (by simpa using hk)).symm.trans
      ((h v hv hk).not.trans (H' v hv hk))
    exact e.surjective.forall.2 fun z _ ↦ ht.ge (ValuationSubring.mem_top z)
  · exact iff_of_false (mt (algebraMap_mem he) hk) (mt (algebraMap_mem hη') hk)

variable (D) in
theorem exists_completion [CharZero k] :
    ∃ C : SmoothCurve k, Nonempty (GenericPoint C.X D) ∧ Nonempty C.Completion := by
  have := IntermediateField.essFiniteType_iff.2 D.fg
  obtain ⟨X, f, η, H, _⟩ := exists_isNormalModel k D.F D.trdeg
  have hZ : IsClosed (⋃ v ∈ D.cusps \ {⊤}, {x | IsCentre η v x}) := by
    refine (D.finite.subset fun _ ↦ And.left).isClosed_biUnion fun v hv ↦ ?_
    obtain e | ⟨x, e⟩ := Set.Subsingleton.eq_empty_or_singleton (s := {x | IsCentre η v x})
      fun _ hx _ hy ↦ IsCentre.unique f hx hy
    · exact e ▸ isClosed_empty
    · exact e ▸ H.isClosed_singleton hv.2 (e.ge rfl)
  obtain ⟨U, hU⟩ : ∃ U : X.Opens, ∀ x, x ∈ Set.range U.ι ↔ ∀ v ∈ D.cusps, v ≠ ⊤ → ¬ IsCentre η v x :=
    ⟨⟨_, hZ.isOpen_compl⟩, by simp⟩
  obtain ⟨ζ, rfl⟩ := exists_lift_of_centre_mem U.ι ((hU _).2 fun _ _ ↦ H.not_isCentre)
  have := H.smooth
  have := H.isReduced
  have := H.isDominant
  have := H.isPreimmersion
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hζ := IsDominant.of_comp_of_isOpenImmersion ζ U.ι
  have hf := (Category.assoc _ _ _).symm.trans H.comp_eq
  have := geometricallyIntegral_of_isDominant D.constants (U.ι ≫ f) ζ hf
  have hcusps (v : ValuationSubring D.F) (hv : v ≠ ⊤) (hk : ∀ c, algebraMap k D.F c ∈ v) :
      v ∉ D.cusps ↔ ∃ g, specMap v.subtype ≫ g = ζ := by
    constructor
    · intro h
      obtain ⟨_, g, hg, rfl⟩ := H.exists_isCentre hk
      obtain ⟨l, rfl⟩ := exists_lift_of_centre_mem U.ι (g := g)
        ((hU _).2 fun w hw _ e ↦ h (H.eq_of_isCentre e ⟨g, hg, rfl⟩ ▸ hw))
      exact ⟨l, by rwa [← Category.assoc, cancel_mono] at hg⟩
    · rintro ⟨g, hg⟩ h
      exact (hU _).1 ⟨centre g, rfl⟩ v h hv ⟨g ≫ U.ι, by rw [reassoc_of% hg], rfl⟩
  have := H.geometricallyIntegral D.constants
  let curve {Y : Scheme} (s : Y ⟶ Spec (.of k)) (h₁ : SmoothOfRelativeDimension 1 s)
      [h₂ : IsSeparated s] [h₃ : QuasiCompact s] [GeometricallyIntegral s] : SmoothCurve k :=
    @SmoothCurve.mk k _ (.mk s) h₁ h₂ h₃ (geometricallyConnected_of_geometricallyIntegral s)
  exact ⟨curve (U.ι ≫ f) (smoothOfRelativeDimension_comp 0 1 U.ι f),
    ⟨⟨ζ, hf, IsPreimmersion.of_comp ζ U.ι, hζ, hcusps⟩⟩,
    ⟨{ curve := curve f H.smooth
       j := Over.homMk U.ι rfl
       isProper := ‹IsProper f›
       isOpenImmersion := inferInstanceAs (IsOpenImmersion U.ι) }⟩⟩

end Curves

open Curves in
theorem curvesOver (k : Type) [Field k] [CharZero k] : CurvesOver k where
  extend C D G Z _ β hβ := by
    have := G.isPreimmersion
    have := G.isDominant
    obtain ⟨g, hg, hs⟩ := exists_extension C.X.hom G.η Z.hom β hβ fun v hv ↦
      hasCentre_of_isProper (hβ.trans G.comp_hom) (Curves.algebraMap_mem G.comp_hom hv)
    exact ⟨Over.homMk g hs, hg⟩
  iso _ _ _ _ := nonempty_iso_of_matchesCusps
  completion C := by
    obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve k C.X C.isSmoothCurve
    obtain ⟨C', ⟨G'⟩, ⟨P⟩⟩ := exists_completion D
    obtain ⟨e⟩ := nonempty_iso_of_matchesCusps .refl G G' fun _ _ _ ↦ Iff.rfl
    have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
    have : IsOpenImmersion (e.hom ≫ P.j).left :=
      inferInstanceAs (IsOpenImmersion (e.hom.left ≫ P.j.left))
    exact ⟨{ curve := P.curve, j := e.hom ≫ P.j }⟩
  generic C P D G := by
    have := G.isPreimmersion
    have := G.isDominant
    have := isIntegral P.curve.X.hom
    have : IsDominant P.j.left := ⟨P.j.left.isOpenEmbedding.isOpen_range.dense ⟨_, centre G.η, rfl⟩⟩
    have h : (G.η ≫ P.j.left) ≫ P.curve.X.hom = specMap (algebraMap k D.F) := by
      rw [Category.assoc, Over.w, G.comp_hom]
    exact ⟨⟨G.η ≫ P.j.left, h, inferInstance, inferInstance, fun v _ hv ↦
      iff_of_true (Set.notMem_empty v) (hasCentre_of_isProper h hv)⟩, rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
