import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianEqualityOfGeometricPoints
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_opens_forall_comp_eq_comp_of_forall_comp_eq_comp
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace EqualizerOpenLocus

theorem mem_range_away_iff {R : Type} [CommRing R] (r : R) (q : PrimeSpectrum R) :
    q ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).base ↔
      q ∈ PrimeSpectrum.basicOpen r := by
  have h := Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r) q
  exact h

theorem exists_basicOpen_fst_comp_eq
    {R : Type} [CommRing R] {A Y : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (τ : A ⟶ Y)
    (c : Spec (CommRingCat.of R) ⟶ Y) (e : Spec (CommRingCat.of R) ⟶ A) (he : e ≫ f = 𝟙 _) (heτ : e ≫ τ = c)
    (s : Spec (CommRingCat.of R)) (hs : ∀ a : A, f.base a = s → τ.base a = c.base s) :
    ∃ r : R, s ∈ PrimeSpectrum.basicOpen r ∧
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) ≫ τ =
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) ≫ f ≫ c := by
  classical
  haveI := hA.proper

  let 𝒲 := Y.affineCover
  let i := 𝒲.idx (c.base s)
  let w : 𝒲.X i ⟶ Y := 𝒲.f i
  have hwopen : IsOpen (Set.range w.base) := w.isOpenEmbedding.isOpen_range
  have hcs : c.base s ∈ Set.range w.base := 𝒲.covers (c.base s)

  let T : Set A := τ.base ⁻¹' Set.range w.base
  have hTopen : IsOpen T := hwopen.preimage τ.base.hom.continuous
  have exists_place_above₆ : ∀ a : A, f.base a = s → a ∈ T := fun a ha => by
    show τ.base a ∈ Set.range w.base
    rw [hs a ha]; exact hcs
  have hclosed : IsClosed (f.base '' Tᶜ) := f.isClosedMap _ hTopen.isClosed_compl
  let V : Set (Spec (CommRingCat.of R)) := (f.base '' Tᶜ)ᶜ ∩ c.base ⁻¹' Set.range w.base
  have hVopen : IsOpen V := hclosed.isOpen_compl.inter (hwopen.preimage c.base.hom.continuous)
  have hsV : s ∈ V := by
    refine ⟨?_, hcs⟩
    rintro ⟨a, ha, hfa⟩
    exact ha (exists_place_above₆ a hfa)

  obtain ⟨_, ⟨r, rfl⟩, hsr, hrV⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hsV hVopen
  refine ⟨r, hsr, ?_⟩

  let lam := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
  let ιr := pullback.fst f lam
  let pr := pullback.snd f lam
  have hrange : ∀ a' : ↥(Limits.pullback f lam), f.base (ιr.base a') ∈ PrimeSpectrum.basicOpen r := by
    intro a'
    have : f.base (ιr.base a') = lam.base (pr.base a') := by
      change (ιr ≫ f).base a' = (pr ≫ lam).base a'
      rw [pullback.condition]
    rw [this]
    exact (mem_range_away_iff r _).mp ⟨_, rfl⟩

  have h1 : Set.range (ιr ≫ τ).base ⊆ Set.range w.base := by
    rintro _ ⟨a', rfl⟩
    have hV' : f.base (ιr.base a') ∈ V := hrV (hrange a')
    have : ιr.base a' ∈ T := by
      by_contra hT
      exact hV'.1 ⟨_, hT, rfl⟩
    exact this
  have h2 : Set.range (lam ≫ c).base ⊆ Set.range w.base := by
    rintro _ ⟨z, rfl⟩
    have hV' : lam.base z ∈ V := hrV ((mem_range_away_iff r _).mp ⟨_, rfl⟩)
    exact hV'.2
  let τr := IsOpenImmersion.lift w (ιr ≫ τ) h1
  let cr := IsOpenImmersion.lift w (lam ≫ c) h2
  have hτr : τr ≫ w = ιr ≫ τ := IsOpenImmersion.lift_fac _ _ _
  have hcr : cr ≫ w = lam ≫ c := IsOpenImmersion.lift_fac _ _ _

  let er : Spec (CommRingCat.of (Localization.Away r)) ⟶ Limits.pullback f lam :=
    pullback.lift (lam ≫ e) (𝟙 _) (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])
  have her_ι : er ≫ ιr = lam ≫ e := pullback.lift_fst _ _ _
  have her_p : er ≫ pr = 𝟙 _ := pullback.lift_snd _ _ _
  have hsec : er ≫ τr = er ≫ pr ≫ cr := by
    rw [← cancel_mono w, Category.assoc, hτr, ← Category.assoc, her_ι, Category.assoc, heτ,
      ← Category.assoc, her_p, Category.id_comp, hcr]

  have hsurj := (hA.surjective_appTop_and_pullback_snd_away).2 r
  have hsec' : ∀ x, er.appTop (pr.appTop x) = x := by
    intro x
    have h := Scheme.Hom.comp_appTop er pr
    rw [her_p, Scheme.Hom.id_appTop] at h
    have := congrArg (fun φ => φ x) h
    simpa using this.symm
  have hc2 : ∀ (u : Limits.pullback f lam ⟶ 𝒲.X i) (v), er.appTop (u.appTop v) = (er ≫ u).appTop v := by
    intro u v
    rw [Scheme.Hom.comp_appTop]
    rfl
  have happ : τr.appTop = (pr ≫ cr).appTop := by
    apply CommRingCat.hom_ext
    ext v
    obtain ⟨x₁, hx₁⟩ := hsurj (τr.appTop v)
    obtain ⟨x₂, hx₂⟩ := hsurj ((pr ≫ cr).appTop v)
    have h1 : er.appTop (τr.appTop v) = er.appTop ((pr ≫ cr).appTop v) := by
      rw [hc2, hc2, hsec]
    have hw : x₁ = x₂ := by
      have e1 : er.appTop (pr.appTop x₁) = er.appTop (pr.appTop x₂) := by
        have a1 : pr.appTop x₁ = τr.appTop v := hx₁
        have a2 : pr.appTop x₂ = (pr ≫ cr).appTop v := hx₂
        rw [a1, a2]; exact h1
      rwa [hsec', hsec'] at e1
    have a1 : pr.appTop x₁ = τr.appTop v := hx₁
    have a2 : pr.appTop x₂ = (pr ≫ cr).appTop v := hx₂
    exact a1.symm.trans (hw ▸ a2)
  have hτr_eq : τr = pr ≫ cr := ext_of_isAffine happ
  have key : ιr ≫ τ = ιr ≫ f ≫ c := by
    rw [← hτr, hτr_eq, Category.assoc, hcr, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (pullback.condition).symm
  exact key

theorem exists_geometric_point {X : Scheme.{0}} (a : X) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : Spec (CommRingCat.of K) ⟶ X),
      x.base (IsLocalRing.closedPoint K) = a := by
  let k := X.residueField a
  let K := AlgebraicClosure k
  refine ⟨K, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ X.fromSpecResidueField a, ?_⟩
  exact X.fromSpecResidueField_apply a _

end EqualizerOpenLocus

open EqualizerOpenLocus in
theorem solution
    {S : Type} [CommRing S] {A Y : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f)
    (g : Y ⟶ Spec (CommRingCat.of S)) (τ : A ⟶ Y) (hτ : τ ≫ g = f)
    (c : Spec (CommRingCat.of S) ⟶ Y) (hc : c ≫ g = 𝟙 _)
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _) (heτ : e ≫ τ = c)
    (s : ↥(Spec (CommRingCat.of S)))
    (hs : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ A),
      f.base (x.base (IsLocalRing.closedPoint K)) = s → x ≫ τ = x ≫ f ≫ c) :
    ∃ U : (Spec (CommRingCat.of S)).Opens, s ∈ U ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ A),
        f.base (x.base (IsLocalRing.closedPoint K)) ∈ U → x ≫ τ = x ≫ f ≫ c := by
  classical

  have hs' : ∀ a : A, f.base a = s → τ.base a = c.base s := by
    intro a ha
    obtain ⟨K, _, _, x, hx⟩ := exists_geometric_point a
    have h := hs K x (by rw [hx]; exact ha)
    have := congrArg (fun φ => φ.base (IsLocalRing.closedPoint K)) h
    change τ.base (x.base _) = c.base (f.base (x.base _)) at this
    rw [hx] at this
    rw [this, ha]
  obtain ⟨r, hsr, key⟩ := exists_basicOpen_fst_comp_eq hA τ c e he heτ s hs'
  refine ⟨PrimeSpectrum.basicOpen r, hsr, ?_⟩
  intro K _ _ x hx

  set φ : S →+* K := (Spec.preimage (x ≫ f)).hom with hφ
  have hxf : x ≫ f = Spec.map (CommRingCat.ofHom φ) := by
    rw [hφ, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hunit : IsUnit (φ r) := by
    have h1 : (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.basicOpen r := by
      rw [← hxf]; exact hx
    change PrimeSpectrum.comap φ (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.basicOpen r at h1
    rw [PrimeSpectrum.mem_basicOpen] at h1
    change φ r ∉ (IsLocalRing.closedPoint K).asIdeal at h1
    by_contra hnu
    exact h1 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  let μ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Localization.Away r)) :=
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift r hunit))
  have hμ : μ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))) = x ≫ f := by
    rw [hxf, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact IsLocalization.Away.lift_comp r hunit
  let x' := pullback.lift x μ hμ.symm
  have hx' : x' ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))) = x :=
    pullback.lift_fst _ _ _
  rw [← hx', Category.assoc, key, Category.assoc]
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_opens_forall_comp_eq_comp_of_forall_comp_eq_comp
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_opens_forall_comp_eq_comp_of_forall_comp_eq_comp
    {S : Type} [CommRing S] {A Y : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f)
    (g : Y ⟶ Spec (CommRingCat.of S)) (τ : A ⟶ Y) (hτ : τ ≫ g = f)
    (c : Spec (CommRingCat.of S) ⟶ Y) (hc : c ≫ g = 𝟙 _)
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _) (heτ : e ≫ τ = c)
    (s : ↥(Spec (CommRingCat.of S)))
    (hs : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ A),
      f.base (x.base (IsLocalRing.closedPoint K)) = s → x ≫ τ = x ≫ f ≫ c) :
    ∃ U : (Spec (CommRingCat.of S)).Opens, s ∈ U ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ A),
        f.base (x.base (IsLocalRing.closedPoint K)) ∈ U → x ≫ τ = x ≫ f ≫ c := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_opens_forall_comp_eq_comp_of_forall_comp_eq_comp.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isClosed_setOf_forall_comp_eq_comp

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace EqualizerClosedLocus

theorem epi_specMap_of_field {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Epi (Spec.map (CommRingCat.ofHom φ)) := by
  letI : Algebra K L := φ.toAlgebra
  haveI : Flat (Spec.map (CommRingCat.ofHom φ)) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  haveI : Surjective (Spec.map (CommRingCat.ofHom φ)) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem exists_geometric_point {X : Scheme.{0}} (a : X) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : Spec (CommRingCat.of K) ⟶ X),
      x.base (IsLocalRing.closedPoint K) = a := by
  let k := X.residueField a
  let K := AlgebraicClosure k
  refine ⟨K, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ X.fromSpecResidueField a, ?_⟩
  exact X.fromSpecResidueField_apply a _

theorem comp_eq_iff_of_field {X Y : Scheme.{0}} (τ σ : X ⟶ Y) {K : Type} [Field K]
    (x : Spec (CommRingCat.of K) ⟶ X) :
    x ≫ τ = x ≫ σ ↔
      X.fromSpecResidueField (x.base (IsLocalRing.closedPoint K)) ≫ τ =
        X.fromSpecResidueField (x.base (IsLocalRing.closedPoint K)) ≫ σ := by
  have hx := X.descResidueField_stalkClosedPointTo_fromSpecResidueField K x
  constructor
  · intro h
    haveI := epi_specMap_of_field (Scheme.descResidueField (Scheme.stalkClosedPointTo x)).hom
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (Scheme.descResidueField (Scheme.stalkClosedPointTo x)).hom)),
      CommRingCat.ofHom_hom, ← Category.assoc, ← Category.assoc, hx]
    exact h
  · intro h
    rw [← hx, Category.assoc, Category.assoc, h]

end EqualizerClosedLocus

open EqualizerClosedLocus in
theorem solution
    {S : Type} [CommRing S] {A Y : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f)
    (g : Y ⟶ Spec (CommRingCat.of S)) [IsSeparated g] (τ : A ⟶ Y) (hτ : τ ≫ g = f)
    (c : Spec (CommRingCat.of S) ⟶ Y) (hc : c ≫ g = 𝟙 _) :
    IsClosed {s : ↥(Spec (CommRingCat.of S)) |
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ A),
        f.base (x.base (IsLocalRing.closedPoint K)) = s → x ≫ τ = x ≫ f ≫ c} := by
  classical
  haveI := hA.smooth

  let B := Spec (CommRingCat.of S)
  let X' : Over B := Over.mk f
  let Y' : Over B := Over.mk g
  let τ' : X' ⟶ Y' := Over.homMk τ hτ
  let σ' : X' ⟶ Y' := Over.homMk (f ≫ c) (by show f ≫ c ≫ g = f; rw [hc, Category.comp_id])
  haveI : IsSeparated Y'.hom := ‹IsSeparated g›
  let ι : (equalizer τ' σ').left ⟶ A := (equalizer.ι τ' σ').left
  haveI : IsClosedImmersion ι := isClosedImmersion_equalizer_ι_left τ' σ'
  let E : Set A := Set.range ι.base
  have hE : IsClosed E := ι.isClosedEmbedding.isClosed_range
  have hιc : ι ≫ τ = ι ≫ f ≫ c := by
    have := equalizer.condition τ' σ'
    have h2 := congrArg CommaMorphism.left this
    simp only [Over.comp_left] at h2
    exact h2

  let P : A → Prop := fun a => A.fromSpecResidueField a ≫ τ = A.fromSpecResidueField a ≫ f ≫ c
  have L1 : ∀ a, P a → a ∈ E := by
    intro a ha
    let W' : Over B := Over.mk (A.fromSpecResidueField a ≫ f)
    let k : W' ⟶ X' := Over.homMk (A.fromSpecResidueField a) rfl
    have hk : k ≫ τ' = k ≫ σ' := by
      ext
      simp only [Over.comp_left, Over.homMk_left, k, τ', σ']
      exact ha
    let l := equalizer.lift k hk
    have hl : l.left ≫ ι = A.fromSpecResidueField a := by
      have := equalizer.lift_ι k hk
      have h2 := congrArg CommaMorphism.left this
      simp only [Over.comp_left] at h2
      exact h2
    refine ⟨l.left.base (IsLocalRing.closedPoint _), ?_⟩
    change (l.left ≫ ι).base _ = a
    rw [hl]
    exact A.fromSpecResidueField_apply a _
  have L2 : ∀ a, a ∈ E → P a := by
    rintro _ ⟨b, rfl⟩
    have nat := ι.SpecMap_residueFieldMap_fromSpecResidueField b
    haveI := epi_specMap_of_field (ι.residueFieldMap b).hom
    show A.fromSpecResidueField (ι.base b) ≫ τ = A.fromSpecResidueField (ι.base b) ≫ f ≫ c
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (ι.residueFieldMap b).hom)), CommRingCat.ofHom_hom,
      ← Category.assoc, nat, ← Category.assoc (Spec.map _), nat, Category.assoc, Category.assoc, hιc]

  have hZ : {s : ↥(Spec (CommRingCat.of S)) |
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ A),
        f.base (x.base (IsLocalRing.closedPoint K)) = s → x ≫ τ = x ≫ f ≫ c} = (f.base '' Eᶜ)ᶜ := by
    ext s
    constructor
    · intro hs
      rintro ⟨a, haE, rfl⟩
      apply haE
      obtain ⟨K, _, _, x, hx⟩ := exists_geometric_point a
      have hconst := hs K x (by rw [hx])
      apply L1
      have := (comp_eq_iff_of_field τ (f ≫ c) x).mp hconst
      rwa [hx] at this
    · intro hs K _ _ x hx
      have haE : x.base (IsLocalRing.closedPoint K) ∈ E := by
        by_contra h
        exact hs ⟨_, h, hx⟩
      exact (comp_eq_iff_of_field τ (f ≫ c) x).mpr (L2 _ haE)
  rw [hZ]
  exact (f.isOpenMap _ hE.isOpen_compl).isClosed_compl
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_isClosed_setOf_forall_comp_eq_comp
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.isClosed_setOf_forall_comp_eq_comp
    {S : Type} [CommRing S] {A Y : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f)
    (g : Y ⟶ Spec (CommRingCat.of S)) [IsSeparated g] (τ : A ⟶ Y) (hτ : τ ≫ g = f)
    (c : Spec (CommRingCat.of S) ⟶ Y) (hc : c ≫ g = 𝟙 _) :
    IsClosed {s : ↥(Spec (CommRingCat.of S)) |
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ A),
        f.base (x.base (IsLocalRing.closedPoint K)) = s → x ≫ τ = x ≫ f ≫ c} := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isClosed_setOf_forall_comp_eq_comp.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eq_schemeHomOverId_of_forall_schemeHomOverComp_eq_quotient_of_isDomain
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc
attribute [-simp] NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

noncomputable section

namespace RigidConnT

variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

def reidx {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    letI := L.pointGroup t; letI := L.pointGroup t'
    SchemeHomOver t f →* SchemeHomOver t' f :=
  letI := L.pointGroup t; letI := L.pointGroup t'
  MonoidHom.mk' (GoodReductionJacobian.schemeHomOverComp ψ hψ) (fun x y => L.mul_natural t t' ψ hψ x y)

theorem inv_natural {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t; letI := L.pointGroup t'
  exact (reidx L t t' ψ hψ).map_inv x

def tauPt (σ : SchemeHomOver f f) : SchemeHomOver f f := L.mul f σ (L.inv f (schemeHomOverId f))

def unitPt : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f := L.one (𝟙 _)

theorem fixed_iff {T : Scheme.{0}} (σ : SchemeHomOver f f) (x : T ⟶ A) :
    x ≫ σ.1 = x ↔ x ≫ (tauPt L σ).1 = x ≫ f ≫ (unitPt L).1 := by
  let t : T ⟶ Spec (CommRingCat.of R) := x ≫ f
  letI := L.pointGroup f; letI := L.pointGroup t
  have hx : x ≫ f = t := rfl

  have h1 : GoodReductionJacobian.schemeHomOverComp x hx (tauPt L σ) =
      L.mul t (GoodReductionJacobian.schemeHomOverComp x hx σ)
        (L.inv t (GoodReductionJacobian.schemeHomOverComp x hx (schemeHomOverId f))) := by
    rw [tauPt, L.mul_natural, inv_natural]

  have h2 : GoodReductionJacobian.schemeHomOverComp (x ≫ f) (Category.comp_id _) (unitPt L) = L.one t :=
    L.one_natural _ _ _ _
  have hid : GoodReductionJacobian.schemeHomOverComp x hx (schemeHomOverId f) = ⟨x, hx⟩ := by
    apply Subtype.ext; simp
  constructor
  · intro hσx
    have hσ' : GoodReductionJacobian.schemeHomOverComp x hx σ = ⟨x, hx⟩ := Subtype.ext (by simpa using hσx)
    have : GoodReductionJacobian.schemeHomOverComp x hx (tauPt L σ) = L.one t := by
      rw [h1, hσ', hid]; exact L.mul_inv_cancel t _
    have e1 := congrArg Subtype.val this
    have e2 := congrArg Subtype.val h2
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc] at e1 e2
    rw [e1, ← e2]
  · intro hτx
    have : GoodReductionJacobian.schemeHomOverComp x hx (tauPt L σ) = L.one t := by
      rw [← h2]; apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc]
      exact hτx
    rw [h1, hid] at this

    have hab : GoodReductionJacobian.schemeHomOverComp x hx σ = ⟨x, hx⟩ := by
      have := this
      change (GoodReductionJacobian.schemeHomOverComp x hx σ) * (⟨x, hx⟩ : SchemeHomOver t f)⁻¹ = 1 at this
      exact mul_inv_eq_one.mp this
    have := congrArg Subtype.val hab
    simpa using this

theorem one_comp_eq_of_hom (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ)) :
    (unitPt L).1 ≫ σ.1 = (unitPt L).1 := by
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of R)))
  have h := hσ (𝟙 _) 1 1
  change NeronModelInfra.schemeHomOverComp ((1 : SchemeHomOver (𝟙 _) f) * 1) σ =
    NeronModelInfra.schemeHomOverComp 1 σ * NeronModelInfra.schemeHomOverComp 1 σ at h
  rw [mul_one] at h
  have h' : NeronModelInfra.schemeHomOverComp (1 : SchemeHomOver (𝟙 _) f) σ = 1 :=
    mul_left_cancel (h.symm.trans (mul_one _).symm)
  exact congrArg Subtype.val h'

theorem main {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (L : RelativeGroupLaw R f) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (𝔭 : Ideal R) [𝔭.IsMaximal]
    (hfix : ∀ (K : Type) [Field K] [IsAlgClosed K] (κ : R ⧸ 𝔭 →+* K)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (κ.comp (Ideal.Quotient.mk 𝔭)))) f),
      NeronModelInfra.schemeHomOverComp x σ = x) :
    σ = NeronModelInfra.schemeHomOverId f := by
  classical
  haveI : IsProper f := hA.proper
  let τ : A ⟶ A := (tauPt L σ).1
  let e₁ : Spec (CommRingCat.of R) ⟶ A := (unitPt L).1
  have hτ : τ ≫ f = f := (tauPt L σ).2
  have he₁ : e₁ ≫ f = 𝟙 _ := (unitPt L).2
  have heσ : e₁ ≫ σ.1 = e₁ := one_comp_eq_of_hom L σ hσ
  have heτ : e₁ ≫ τ = e₁ := by
    have := (fixed_iff L σ e₁).mp heσ
    rw [this, ← Category.assoc, he₁, Category.id_comp]

  let Z : Set ↥(Spec (CommRingCat.of R)) := {s | ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ A),
    f.base (x.base (IsLocalRing.closedPoint K)) = s → x ≫ τ = x ≫ f ≫ e₁}
  have hZc : IsClosed Z :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.isClosed_setOf_forall_comp_eq_comp hA f τ hτ e₁ he₁
  have hZo : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    obtain ⟨U, hsU, hU⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_opens_forall_comp_eq_comp_of_forall_comp_eq_comp
      hA f τ hτ e₁ he₁ e₁ he₁ heτ s hs
    exact ⟨U, fun s' hs' K _ _ x hx => hU K x (hx ▸ hs'), U.isOpen, hsU⟩

  have h𝔭 : (⟨𝔭, inferInstance⟩ : PrimeSpectrum R) ∈ Z := by
    intro K _ _ x hx
    obtain ⟨φ, hφ⟩ : ∃ φ : R →+* K, x ≫ f = Spec.map (CommRingCat.ofHom φ) :=
      ⟨(Spec.preimage (x ≫ f)).hom, by rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩
    have hpt : (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint K) = ⟨𝔭, inferInstance⟩ := by
      rw [← hφ]; exact hx
    have hker : ∀ r ∈ 𝔭, φ r = 0 := by
      intro r hr
      have hr' : r ∈ ((Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint K)).asIdeal := by
        rw [hpt]; exact hr
      change φ r ∈ IsLocalRing.maximalIdeal K at hr'
      rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hr'
    let κ : R ⧸ 𝔭 →+* K := Ideal.Quotient.lift 𝔭 φ hker
    have hκ : κ.comp (Ideal.Quotient.mk 𝔭) = φ := Ideal.Quotient.lift_comp_mk 𝔭 φ hker
    have hxf : x ≫ f = Spec.map (CommRingCat.ofHom (κ.comp (Ideal.Quotient.mk 𝔭))) := by rw [hκ]; exact hφ
    have := congrArg Subtype.val (hfix K κ ⟨x, hxf⟩)
    simp only [NeronModelInfra.schemeHomOverComp_coe] at this
    exact (fixed_iff L σ x).mp this

  have hZ : Z = Set.univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨_, h𝔭⟩

  apply Subtype.ext
  rw [schemeHomOverId_coe]
  refine GoodReductionJacobian.AbelianSchemePropertyBundle.eq_of_one_comp_eq_one_comp_of_forall_comp_eq_comp_of_isAlgClosed
    hA L σ.1 (𝟙 A) σ.2 (Category.id_comp _) ?_ ?_
  · rw [Category.comp_id]; exact heσ
  · intro K _ _ x
    rw [Category.comp_id]
    have hmem : f.base (x.base (IsLocalRing.closedPoint K)) ∈ Z := by rw [hZ]; trivial
    exact (fixed_iff L σ x).mpr (hmem K x rfl)

end RigidConnT

end

theorem solution
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (L : RelativeGroupLaw R f) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (𝔭 : Ideal R) [𝔭.IsMaximal]
    (hfix : ∀ (K : Type) [Field K] [IsAlgClosed K] (κ : R ⧸ 𝔭 →+* K)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (κ.comp (Ideal.Quotient.mk 𝔭)))) f),
      NeronModelInfra.schemeHomOverComp x σ = x) :
    σ = NeronModelInfra.schemeHomOverId f :=
  RigidConnT.main hA L σ hσ 𝔭 hfix

end S_GoodReductionJacobian_AbelianSchemePropertyBundle_eq_schemeHomOverId_of_forall_schemeHomOverComp_eq_quotient_of_isDomain
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc
attribute [-simp] NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.eq_schemeHomOverId_of_forall_schemeHomOverComp_eq_quotient_of_isDomain
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (L : RelativeGroupLaw R f) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (𝔭 : Ideal R) [𝔭.IsMaximal]
    (hfix : ∀ (K : Type) [Field K] [IsAlgClosed K] (κ : R ⧸ 𝔭 →+* K)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (κ.comp (Ideal.Quotient.mk 𝔭)))) f),
      NeronModelInfra.schemeHomOverComp x σ = x) :
    σ = NeronModelInfra.schemeHomOverId f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eq_schemeHomOverId_of_forall_schemeHomOverComp_eq_quotient_of_isDomain.solution
end
