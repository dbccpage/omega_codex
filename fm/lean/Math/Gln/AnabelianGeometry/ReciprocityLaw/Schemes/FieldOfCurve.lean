import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Genus
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.FiniteCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Compare
variable {k F : Type} [Field k] [Field F] [Algebra k F] {C : Over (Spec (.of k))}

theorem exists_functionField_equiv {X : Scheme.{0}} [IsIntegral X] (η : Spec (.of F) ⟶ X)
    [hp : IsPreimmersion η] [IsDominant η] : ∃ e : X.functionField ≃+* F,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk (genericPoint X) = η := by
  obtain ⟨f, hf⟩ := Cusps.exists_factor_stalk η (x := genericPoint X) <|
    specializes_iff_mem_closure.2 <|
      closure_mono (by rintro _ ⟨y, rfl⟩; exact congrArg η (Subsingleton.elim _ _)) (η.denseRange _)
  rw [← hf, IsPreimmersion.comp_iff, IsPreimmersion.SpecMap_iff] at hp
  let g : X.functionField →+* F := f.hom
  exact ⟨.ofBijective g ⟨g.injective, (g.surjectiveOnStalks_iff_of_isLocalHom).1 hp.2⟩, hf⟩

theorem exists_generic (hC : IsSmoothCurve C) (η : Spec (.of F) ⟶ C.left) [IsPreimmersion η]
    [IsDominant η] (hη : η ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k F))) :
    ∃ G : SectionsAndComplements.SchemesToFields.Generic C F, G.η = η := by
  obtain ⟨_, -, -, _⟩ := hC
  have := GeometricallyConnected.connectedSpace_of_subsingleton C.hom
  have := SectionsAndComplements.SchemesToFields.isIntegral_of_smooth (X := C)
  have hle {U : C.left.Opens} (h : (U : Set C.left).Nonempty) : ⊤ ≤ η ⁻¹ᵁ U := fun x _ => by
    obtain ⟨y, hy⟩ := η.denseRange.exists_mem_open U.isOpen h
    rwa [Subsingleton.elim y x] at hy
  refine ⟨⟨η, hη, hle, SectionsAndComplements.SchemesToFields.isDedekindDomain_of_smooth, fun {U} hU h => ?_⟩, rfl⟩
  have : Nonempty U := h.to_subtype
  obtain ⟨e, he⟩ := exists_functionField_equiv η
  have hev : SectionsAndComplements.SchemesToFields.ev η U (hle h) = e.toRingHom.comp (algebraMap _ C.left.functionField) := by
    refine SectionsAndComplements.SchemesToFields.ev_unique hU _ (.trans ?_ he)
    rw [← hU.fromSpecStalk_eq_fromSpecStalk
      (((genericPoint_spec C.left).mem_open_set_iff U.isOpen).2 (by simpa using h))]
    exact Spec.map_comp_assoc (C.left.germToFunctionField U) (CommRingCat.ofHom e.toRingHom) _
  change @IsFractionRing Γ(C.left, U) _ F _ (SectionsAndComplements.SchemesToFields.ev η U (hle h)).toAlgebra
  rw [hev]
  exact (IsLocalization.isLocalization_iff_of_ringEquiv _ e).1
    (functionField_isFractionRing_of_isAffineOpen C.left U hU)

theorem exists_genericPoint (C : Over (Spec (.of k))) [IsIntegral C.left] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (F : IntermediateField k Ω)
      (η : Spec (.of F) ⟶ C.left), IsAlgClosed Ω ∧ Algebra.IsAlgebraic F Ω ∧ IsPreimmersion η ∧
      IsDominant η ∧ η ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
  obtain ⟨L, _, η, _, _⟩ : ∃ (L : Type) (_ : Field L) (η : Spec (.of L) ⟶ C.left),
      IsPreimmersion η ∧ IsDominant η := by
    refine ⟨C.left.functionField, inferInstance, C.left.fromSpecStalk (genericPoint C.left),
      inferInstanceAs (IsPreimmersion (C.left.fromSpecStalk _)), ⟨fun x => ?_⟩⟩
    refine closure_mono (Set.singleton_subset_iff.2 ?_) (genericPoint_specializes x).mem_closure
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  obtain ⟨c, hc⟩ := Spec.map_surjective (η ≫ C.hom)
  let _ : Algebra k L := c.hom.toAlgebra
  let i := IsScalarTower.toAlgHom k L (AlgebraicClosure L)
  let e : L ≃ₐ[k] i.fieldRange := AlgEquiv.ofInjectiveField i
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, i.fieldRange,
    Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ η, inferInstance, ⟨fun x => ?_⟩, inferInstance,
    inferInstance, ?_⟩
  · exact ((Algebra.IsIntegral.isIntegral (R := L) x).map_of_comp_eq e.toRingEquiv.toRingHom
      (RingHom.id _) rfl).isAlgebraic
  · rw [Category.assoc, ← hc, ← Spec.map_comp]
    exact congrArg _ (CommRingCat.hom_ext (RingHom.ext e.commutes))

open IntermediateField in
theorem essFiniteType_and_trdeg {t : F} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ F] :
    Algebra.EssFiniteType k F ∧ Algebra.trdeg k F = 1 := by
  have : Algebra.EssFiniteType k k⟮t⟯ :=
    IntermediateField.essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton t))
  have h : IsTranscendenceBasis k fun _ : Unit => t := by
    refine (algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]
    exact isAlgebraic_adjoin_iff_top.1 inferInstance
  exact ⟨.comp k k⟮t⟯ F, by simpa using h.cardinalMk_eq_trdeg.symm⟩

end Compare

theorem fieldOfCurve : FieldOfCurve := by
  intro k _ _ C hC
  have := hC.smooth
  have := hC.connected
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := GeometricallyConnected.connectedSpace_of_subsingleton C.hom
  have := SectionsAndComplements.SchemesToFields.isIntegral_of_smooth (X := C)
  obtain ⟨Ω, _, _, F, η, _, ha, hp, hd, hη⟩ := Compare.exists_genericPoint C
  obtain ⟨G, -⟩ := Compare.exists_generic hC η hη
  obtain ⟨t, ht, _⟩ := G.isCurve.finite
  obtain ⟨hfg, htr⟩ := Compare.essFiniteType_and_trdeg ht
  exact ⟨⟨Ω, F, IntermediateField.essFiniteType_iff.1 hfg, htr,
    eq_bot_iff.2 fun a h => G.isCurve.const a (mem_algebraicClosure_iff.1 h), ha, _,
    finite_cusps htr C η hη⟩, ⟨η, hη, hp, hd, fun v _ hv => not_and_not_right.trans
      (imp_iff_right hv)⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
