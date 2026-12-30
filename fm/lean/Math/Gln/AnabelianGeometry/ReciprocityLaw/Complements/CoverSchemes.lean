import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Comparison

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Covers
open CategoryTheory AlgebraicGeometry Limits Schemes SectionsAndComplements.SchemesToFields

variable {k : Type} [Field k] {C : Over (Spec (.of k))}

theorem exists_comparison [CharZero k] {D : FieldCurve k} (G : GenericPoint C D)
    (hC : IsSmoothCurve C) (ξ : SectionsAndComplements.GeomPoint C) : ∃ P : Comparison G ξ,
      ∀ (Y : SectionsAndComplements.Cover C) (y : (fib (sp (algebraMap D.F D.Ω) ≫ G.η)).obj Y) (L : Type) [Field L]
        [Algebra k L] [FiniteDimensional k L] (c : Y.obj.left ⟶ Spec (.of L)),
        c ≫ sp (algebraMap k L) = Y.obj.hom ≫ C.hom →
          sp P.ι.toRingHom ≫ SectionsAndComplements.pt (P.path.hom.app Y y) ≫ c = lft y ≫ c := by
  obtain ⟨η, hη, _, _, hcusps⟩ := G
  obtain ⟨G, rfl⟩ := Compare.exists_generic hC η hη
  obtain ⟨_, _, -, _⟩ := hC
  have : IsAlgClosure D.F D.Ω := ⟨inferInstance, inferInstance⟩
  have hS : G.Cusps D.cusps := fun v hv => hcusps v hv.ne hv.mem
  obtain ⟨ι⟩ := SectionsAndComplements.FunctionField₂.nonempty_ι (k := k) D.cusps
  obtain ⟨w, h⟩ := exists_lies G G.isCurve ι hS ξ
  obtain ⟨f, hf⟩ := G.exists_equiv G.isCurve hS h.path
  have e := IsAlgClosure.equiv D.F (AlgebraicClosure D.F) D.Ω
  let j := e.toAlgHom.comp (SectionsAndComplements.FunctionField₂.unr k D.F D.cusps).val
  obtain ⟨ρ, hc, hs, hρ⟩ := Compare.exists_restriction j
  have hj (s x y) : ρ s x = y ↔ s (j x) = j y := hρ s x ▸ j.injective.eq_iff.symm
  obtain ⟨q, hq⟩ := Compare.exists_fibre_iso G hS e
  have hact (s : D.Ω ≃ₐ[D.F] D.Ω) : galAut _ G.η (ρ s) ≪≫ q = q ≪≫ galAut _ G.η s := by
    ext Y y
    refine fibre_point_ext ?_
    change lft (q.hom.app Y ((galAut _ G.η (ρ s)).hom.app Y y)) = sp _ ≫ lft (q.hom.app Y y)
    rw [hq, hq, lift_galAut, specMap_comp_assoc₂, specMap_comp_assoc₂]
    congr 2
    exact RingHom.ext (hρ s)
  refine ⟨⟨(j.restrictScalars k).comp ι, q.symm ≪≫ h.path, f.toMonoidHom.comp ρ,
    fun s Y y y' hy => ?_, f.continuous.comp hc, f.surjective.comp hs, Subgroup.ext fun s => ?_,
    fun s σ => ?_⟩, fun Y y L _ _ _ c hc => ?_⟩
  · obtain rfl : y' = (galAut _ G.η s).hom.app Y y := fibre_point_ext hy
    exact congr($(Compare.trans_conj (hact s) (hf (ρ s))).hom.app Y y)
  · rw [Compare.mem_kernel_iff e]
    exact f.map_eq_one_iff.trans (AlgEquiv.ext_iff.trans (forall_congr' fun x => hj s x x))
  · change SectionsAndComplements.Above (f (ρ s)) σ ↔ _
    rw [hf, h.above_iff h, SectionsAndComplements.FunctionField₂.constantProjection_eq_iff]
    exact forall_congr' fun y => hj s _ _
  · have hy : q.hom.app Y (q.inv.app Y y) = y := (q.app Y).toEquiv.apply_symm_apply y
    refine .trans ?_ (congrArg (lft · ≫ c) hy)
    dsimp only
    rw [hq, Category.assoc, ← h.path_const _ L c hc, specMap_comp_assoc₂]
    rfl

section points
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]

theorem exists_isPreimmersion [IsGalois F Ω] (i : E →ₐ[F] Ω) {Z : Scheme.{0}} (π : Z ⟶ C.left)
    [IsFinite π] [Etale π] (η : Spec (.of F) ⟶ C.left) [IsPreimmersion η] (z : Spec (.of Ω) ⟶ Z)
    (hz : z ≫ π = sp (algebraMap F Ω) ≫ η)
    (h : ∀ s : Ω ≃ₐ[F] Ω, sp (s : Ω →+* Ω) ≫ z = z ↔ ∀ x, s (i x) = i x) :
    ∃ ζ : Spec (.of E) ⟶ Z, IsPreimmersion ζ ∧ sp (i : E →+* Ω) ≫ ζ = z := by
  obtain ⟨B, _, _, -, -, b, hb⟩ := exists_algebra η ⟨.mk π, ‹_›, ‹_›⟩
  change Spec (.of B) ⟶ Z at b
  change IsPullback b _ π η at hb
  have : IsPreimmersion b := MorphismProperty.of_isPullback (P := @IsPreimmersion) hb.flip ‹_›
  obtain ⟨β, rfl⟩ : ∃ β : B →ₐ[F] Ω, sp (β : B →+* Ω) ≫ b = z := by
    obtain ⟨β, hβ⟩ := exists_specMap_eq₃ (hb.lift _ _ hz)
    have e : sp (β.comp (algebraMap F B)) = sp (algebraMap F Ω) := by rw [← sp_comp, hβ, hb.lift_snd]
    exact ⟨⟨β, RingHom.congr_fun (specMap_injective₁₂ e)⟩, (congrArg (· ≫ b) hβ).trans (hb.lift_fst ..)⟩
  let R := β.range.toIntermediateField' (Subalgebra.isField_of_algebraic _)
  have hR : R = i.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup R,
      ← InfiniteGalois.fixedField_fixingSubgroup i.fieldRange]
    refine congrArg _ (Subgroup.ext fun s => ?_)
    rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    refine (Set.forall_mem_range (f := β)).trans
      (.trans ?_ ((h s).trans (Set.forall_mem_range (f := i) (p := fun x => s x = x)).symm))
    rw [specMap_comp_assoc₂, cancel_mono]
    exact ⟨fun e => congrArg sp (RingHom.ext e), fun e => RingHom.congr_fun (specMap_injective₁₂ e)⟩
  obtain ⟨g, hg⟩ : ∃ g : B →+* E, ∀ x, i (g x) = β x :=
    let e := AlgEquiv.ofInjectiveField i
    let β' := β.codRestrict i.range fun x => hR.le ⟨x, rfl⟩
    ⟨(e.symm.toAlgHom.comp β').toRingHom, fun x => congrArg Subtype.val (e.apply_symm_apply (β' x))⟩
  have : IsClosedImmersion (sp g) := .spec_of_surjective _ fun y =>
    let ⟨x, hx⟩ := hR.ge (show i y ∈ i.fieldRange from ⟨y, rfl⟩)
    ⟨x, i.injective ((hg x).trans hx)⟩
  exact ⟨sp g ≫ b, inferInstance,
    (specMap_comp_assoc₂ ..).trans (congrArg (sp · ≫ b) (RingHom.ext hg))⟩

variable {Z T : Scheme.{0}} (π : Z ⟶ T) (ζ : Spec (.of E) ⟶ Z)

theorem isDominant_of_comp [IsFinite π] [IrreducibleSpace Z] [IsDominant (ζ ≫ π)] :
    IsDominant ζ := by
  let x : Spec (.of E) := IsLocalRing.closedPoint E
  have hx : π (ζ x) ⤳ π (genericPoint Z) := specializes_iff_mem_closure.2 <|
    closure_mono (by rintro _ ⟨y, rfl⟩; exact congrArg (ζ ≫ π) (Subsingleton.elim y x))
      ((ζ ≫ π).denseRange _)
  have hs := genericPoint_specializes (ζ x)
  have e := (π.isDiscrete_preimage_singleton (π (ζ x))).eq_of_specializes hs
    ((hs.map π.continuous).antisymm hx).eq rfl
  exact ⟨fun y => closure_mono (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨x, e.symm⟩))
    (genericPoint_specializes y).mem_closure⟩

theorem hasCentre_comp_iff [IsProper π] (v : ValuationSubring E) :
    Cusps.HasCentre (ζ ≫ π) v ↔ Cusps.HasCentre ζ v :=
  ⟨fun ⟨g, hg⟩ => (existsUnique_lift v π ζ g hg.symm).exists.imp fun _ h => h.1, fun h => h.comp π⟩

theorem isDominant_of_isNorm [Algebra k F] {G : Generic C F} [IsDominant G.η] {Y : SectionsAndComplements.Cover C}
    {y : (fib (G.ext E)).obj Y} (h : IsNorm G E Y y) : IsDominant (lft y) := by
  refine ⟨(G.η.denseRange.preimage Y.obj.hom.isOpenMap).mono ?_⟩
  rintro x ⟨p, hp⟩
  obtain ⟨t, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback x p hp.symm
  obtain ⟨L, _, r, u, rfl⟩ : ∃ (L : Type) (_ : Field L) (r : Spec (.of L) ⟶ pullback Y.obj.hom G.η)
      (u : _), r u = t := ⟨(pullback Y.obj.hom G.η).residueField t, inferInstance,
        Scheme.fromSpecResidueField _ t, default, Scheme.fromSpecResidueField_apply ..⟩
  obtain ⟨g, hg⟩ := exists_specMap_eq₃ (r ≫ pullback.snd _ _)
  let _ := g.toAlgebra
  obtain ⟨j, hj, -⟩ := h.points L (mkFib (r ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← hg]))
  exact ⟨sp (j : E →+* L) u, congr($hj u)⟩

end points

theorem smooth_of_comp [CharZero k] {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
    {Z : Scheme.{0}} (c : Z ⟶ Spec (.of L))
    (h : SmoothOfRelativeDimension 1 (c ≫ sp (algebraMap k L))) : SmoothOfRelativeDimension 1 c := by
  have : Algebra.Etale k L :=
    ⟨.of_isSeparable k L, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  have : Etale (sp (algebraMap k L)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 this)
  generalize sp (algebraMap k L) = q at *
  let g : Z ⟶ pullback (c ≫ q) q := pullback.lift (𝟙 Z) c (Category.id_comp _)
  have : Etale (g ≫ pullback.fst _ _) := by rw [pullback.lift_fst]; infer_instance
  have := Etale.of_comp g (pullback.fst _ _)
  have : SmoothOfRelativeDimension 1 (pullback.snd (c ≫ q) q) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback (.of_hasPullback _ _) h
  have := smoothOfRelativeDimension_comp 0 1 g (pullback.snd _ _)
  rwa [pullback.lift_snd] at this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Covers
