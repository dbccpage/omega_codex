import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianPointedMorphismIsHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.ProperFlatFinitePresentationLocal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfFibre
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.HomSchemeRepresentable
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.EqualizerOfSeparated
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_forall_mul_comp_eq_iff_one_comp_eq_of_abelianSchemePropertyBundle
attribute [-instance] instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin
attribute [-instance] AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace UnitSectionLift

theorem lift_one_eq {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {S' : Type} [CommRing S']
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S'))
    (h1 : (L.one (t' ≫ s)).1 ≫ f = t' ≫ s) (h2 : (L.one s).1 ≫ f = 𝟙 _ ≫ s) :
    pullback.lift (L.one (t' ≫ s)).1 t' h1 = t' ≫ pullback.lift (L.one s).1 (𝟙 _) h2 := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
    have h := congrArg Subtype.val (L.one_natural s (t' ≫ s) t' rfl)
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
    exact h.symm
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id]

end UnitSectionLift

theorem solution
    (S : Type) [CommRing S] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (g : B ⟶ Spec (CommRingCat.of S))
    (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
    (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
          (LB.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) ↔
      pullback.lift (LA.one s).1 (𝟙 _) (by rw [Category.id_comp]; exact (LA.one s).2) ≫ φ = (LB.one s).1 := by

  let LA' := LA.baseChange s
  let LB' := LB.baseChange s
  have hA' : AbelianSchemePropertyBundle S' (pullback.snd f s) :=
    hA.of_isPullback (IsPullback.of_hasPullback f s)
  have hB' : AbelianSchemePropertyBundle S' (pullback.snd g s) :=
    hB.of_isPullback (IsPullback.of_hasPullback g s)
  let φ' : SchemeHomOver (pullback.snd f s) (pullback.snd g s) :=
    ⟨pullback.lift φ (pullback.snd f s) hφ, pullback.lift_snd _ _ _⟩
  constructor
  ·
    intro hmul
    have h := hmul (Spec (CommRingCat.of S')) (𝟙 _) (LA.one (𝟙 _ ≫ s)) (LA.one (𝟙 _ ≫ s))
    simp only [LA.one_mul] at h

    set Z : SchemeHomOver (𝟙 _ ≫ s) g :=
      ⟨pullback.lift (LA.one (𝟙 _ ≫ s)).1 (𝟙 _) (LA.one (𝟙 _ ≫ s)).2 ≫ φ, by
        rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩ with hZ
    have hZZ : LB.mul _ Z Z = Z := (Subtype.ext h).symm
    have hZ1 : Z = LB.one (𝟙 _ ≫ s) := by
      calc Z = LB.mul _ (LB.one _) Z := (LB.one_mul _ _).symm
        _ = LB.mul _ (LB.mul _ (LB.inv _ Z) Z) Z := by rw [LB.inv_mul_cancel]
        _ = LB.mul _ (LB.inv _ Z) (LB.mul _ Z Z) := by rw [LB.mul_assoc]
        _ = LB.mul _ (LB.inv _ Z) Z := by rw [hZZ]
        _ = LB.one _ := LB.inv_mul_cancel _ _
    have hZ1' := congrArg Subtype.val hZ1
    rw [hZ] at hZ1'
    dsimp only at hZ1'
    have hB1 := congrArg Subtype.val (LB.one_natural s (𝟙 _ ≫ s) (𝟙 _) rfl)
    rw [GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp] at hB1
    rw [UnitSectionLift.lift_one_eq LA s (𝟙 _) (LA.one (𝟙 _ ≫ s)).2
        (by rw [Category.id_comp]; exact (LA.one s).2), Category.id_comp, ← hB1] at hZ1'
    exact hZ1'
  ·
    intro hunit
    have hφ' : NeronModelInfra.schemeHomOverComp (LA'.one (𝟙 _)) φ' = LB'.one (𝟙 _) := by
      apply Subtype.ext
      rw [NeronModelInfra.schemeHomOverComp_coe]
      apply pullback.hom_ext
      · simp only [LA', LB', φ', RelativeGroupLaw.baseChange_one, RelativeGroupLaw.baseChangePointOfBase_coe,
          Category.assoc, pullback.lift_fst]
        rw [UnitSectionLift.lift_one_eq LA s (𝟙 _) (LA.one (𝟙 _ ≫ s)).2 (by rw [Category.id_comp]; exact (LA.one s).2),
          Category.id_comp, hunit]
        have hB1 := congrArg Subtype.val (LB.one_natural s (𝟙 _ ≫ s) (𝟙 _) rfl)
        rw [GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp] at hB1
        exact hB1
      · simp only [φ', Category.assoc, pullback.lift_snd]
        rw [(LA'.one (𝟙 _)).2, (LB'.one (𝟙 _)).2]
    intro T t' P Q
    let x : SchemeHomOver t' (pullback.snd f s) := RelativeGroupLaw.baseChangePointOfBase s P
    let y : SchemeHomOver t' (pullback.snd f s) := RelativeGroupLaw.baseChangePointOfBase s Q
    have Hxy := congrArg (fun z => z.1 ≫ pullback.fst g s)
      (hA'.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one hB' LA' LB' φ' hφ' t' x y)
    simp only [NeronModelInfra.schemeHomOverComp_coe, LA', LB', x, y, φ', RelativeGroupLaw.baseChange_mul,
      RelativeGroupLaw.baseChangePointOfBase_coe, RelativeGroupLaw.baseChangePointToBase_ofBase,
      Category.assoc, pullback.lift_fst] at Hxy
    rw [Hxy]
    congr 2 <;> apply Subtype.ext <;>
      simp only [RelativeGroupLaw.baseChangePointToBase_coe, NeronModelInfra.schemeHomOverComp_coe,
        RelativeGroupLaw.baseChangePointOfBase_coe, Category.assoc, pullback.lift_fst]
end S_GoodReductionJacobian_RelativeGroupLaw_forall_mul_comp_eq_iff_one_comp_eq_of_abelianSchemePropertyBundle
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin
attribute [-instance] AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt
attribute [-simp] AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.forall_mul_comp_eq_iff_one_comp_eq_of_abelianSchemePropertyBundle
    (S : Type) [CommRing S] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (g : B ⟶ Spec (CommRingCat.of S))
    (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
    (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
          (LB.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) ↔
      pullback.lift (LA.one s).1 (𝟙 _) (by rw [Category.id_comp]; exact (LA.one s).2) ≫ φ = (LB.one s).1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_forall_mul_comp_eq_iff_one_comp_eq_of_abelianSchemePropertyBundle.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm
attribute [-simp] NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false
p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp GoodReductionJacobian"

noncomputable section

namespace HomSchemeUnramified

theorem map_one_of_map_mul {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {A₁ A₂ T₁ T₂ : Scheme.{0}}
    {f₁ : A₁ ⟶ Spec (CommRingCat.of R₁)} {f₂ : A₂ ⟶ Spec (CommRingCat.of R₂)}
    (G₁ : RelativeGroupLaw R₁ f₁) (G₂ : RelativeGroupLaw R₂ f₂)
    {t₁ : T₁ ⟶ Spec (CommRingCat.of R₁)} {t₂ : T₂ ⟶ Spec (CommRingCat.of R₂)}
    (φ : SchemeHomOver t₁ f₁ → SchemeHomOver t₂ f₂)
    (hφ : ∀ x y, φ (G₁.mul t₁ x y) = G₂.mul t₂ (φ x) (φ y)) :
    φ (G₁.one t₁) = G₂.one t₂ := by
  letI := G₁.pointGroup t₁
  letI := G₂.pointGroup t₂
  exact map_one (MonoidHom.mk' φ hφ)

theorem map_inv_of_map_mul {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {A₁ A₂ T₁ T₂ : Scheme.{0}}
    {f₁ : A₁ ⟶ Spec (CommRingCat.of R₁)} {f₂ : A₂ ⟶ Spec (CommRingCat.of R₂)}
    (G₁ : RelativeGroupLaw R₁ f₁) (G₂ : RelativeGroupLaw R₂ f₂)
    {t₁ : T₁ ⟶ Spec (CommRingCat.of R₁)} {t₂ : T₂ ⟶ Spec (CommRingCat.of R₂)}
    (φ : SchemeHomOver t₁ f₁ → SchemeHomOver t₂ f₂)
    (hφ : ∀ x y, φ (G₁.mul t₁ x y) = G₂.mul t₂ (φ x) (φ y)) (x : SchemeHomOver t₁ f₁) :
    φ (G₁.inv t₁ x) = G₂.inv t₂ (φ x) := by
  letI := G₁.pointGroup t₁
  letI := G₂.pointGroup t₂
  exact map_inv (MonoidHom.mk' φ hφ) x

theorem inv_natural {R : Type} [CommRing R] {A T T' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) =
      G.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) :=
  map_inv_of_map_mul G G (GoodReductionJacobian.schemeHomOverComp ψ hψ) (G.mul_natural t t' ψ hψ) x

structure HData (S : Type) [CommRing S] (S' : Type) [CommRing S'] where
  A : Scheme.{0}
  B : Scheme.{0}
  f : A ⟶ Spec (CommRingCat.of S)
  g : B ⟶ Spec (CommRingCat.of S)
  LA : RelativeGroupLaw S f
  LB : RelativeGroupLaw S g
  s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)
  φ₁ : pullback f s ⟶ B
  φ₂ : pullback f s ⟶ B
  hφ₁ : φ₁ ≫ g = pullback.snd f s ≫ s
  hφ₂ : φ₂ ≫ g = pullback.snd f s ≫ s
  hhom₁ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
    pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ₁ =
      (LB.mul (t' ≫ s)
        ⟨pullback.lift P.1 t' P.2 ≫ φ₁, by rw [Category.assoc, hφ₁, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ φ₁, by rw [Category.assoc, hφ₁, ← Category.assoc, pullback.lift_snd]⟩).1
  hhom₂ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
    pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ₂ =
      (LB.mul (t' ≫ s)
        ⟨pullback.lift P.1 t' P.2 ≫ φ₂, by rw [Category.assoc, hφ₂, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ φ₂, by rw [Category.assoc, hφ₂, ← Category.assoc, pullback.lift_snd]⟩).1

namespace HData

variable {S : Type} [CommRing S] {S' : Type} [CommRing S'] (D : HData S S')

abbrev A' : Scheme.{0} := pullback D.f D.s
abbrev p : D.A' ⟶ Spec (CommRingCat.of S') := pullback.snd D.f D.s
abbrev tA : D.A' ⟶ Spec (CommRingCat.of S) := D.p ≫ D.s

def Φ₁ : SchemeHomOver D.tA D.g := ⟨D.φ₁, D.hφ₁⟩
def Φ₂ : SchemeHomOver D.tA D.g := ⟨D.φ₂, D.hφ₂⟩

def δpt : SchemeHomOver D.tA D.g := D.LB.mul D.tA D.Φ₁ (D.LB.inv D.tA D.Φ₂)
def εpt : SchemeHomOver D.tA D.g := D.LB.one D.tA

abbrev δ : D.A' ⟶ D.B := D.δpt.1
abbrev ε : D.A' ⟶ D.B := D.εpt.1

theorem φ_eq_of_δ_eq_ε (h : D.δpt = D.εpt) : D.φ₁ = D.φ₂ := by
  letI := D.LB.pointGroup D.tA
  have h' : D.Φ₁ * D.Φ₂⁻¹ = 1 := h
  have : D.Φ₁ = D.Φ₂ := mul_inv_eq_one.mp h'
  exact congrArg Subtype.val this

theorem comp_δ {T : Scheme.{0}} (x : T ⟶ D.A') :
    x ≫ D.δ = (D.LB.mul (x ≫ D.tA) (GoodReductionJacobian.schemeHomOverComp x rfl D.Φ₁)
      (D.LB.inv (x ≫ D.tA) (GoodReductionJacobian.schemeHomOverComp x rfl D.Φ₂))).1 := by
  have := congrArg Subtype.val (D.LB.mul_natural D.tA (x ≫ D.tA) x rfl D.Φ₁ (D.LB.inv D.tA D.Φ₂))
  rw [inv_natural] at this
  exact this

theorem comp_ε {T : Scheme.{0}} (x : T ⟶ D.A') : x ≫ D.ε = (D.LB.one (x ≫ D.tA)).1 := by
  have := congrArg Subtype.val (D.LB.one_natural D.tA (x ≫ D.tA) x rfl)
  exact this

theorem comp_δ_eq_comp_ε_of {T : Scheme.{0}} (x : T ⟶ D.A') (h : x ≫ D.φ₁ = x ≫ D.φ₂) :
    x ≫ D.δ = x ≫ D.ε := by
  rw [comp_δ, comp_ε]
  have hx : GoodReductionJacobian.schemeHomOverComp x rfl D.Φ₁ =
      GoodReductionJacobian.schemeHomOverComp x rfl D.Φ₂ := Subtype.ext h
  rw [hx, D.LB.mul_inv_cancel]

theorem ε_eq : D.ε = D.tA ≫ (D.LB.one (𝟙 _)).1 := by
  have := congrArg Subtype.val (D.LB.one_natural (𝟙 _) D.tA D.tA (Category.comp_id _))
  exact this.symm

def σ : Spec (CommRingCat.of S') ⟶ D.A' :=
  pullback.lift (D.LA.one (𝟙 _ ≫ D.s)).1 (𝟙 _) (D.LA.one (𝟙 _ ≫ D.s)).2

@[scoped simp] theorem σ_p : D.σ ≫ D.p = 𝟙 _ := pullback.lift_snd _ _ _

theorem σ_φ₁ : D.σ ≫ D.φ₁ = (D.LB.one (𝟙 _ ≫ D.s)).1 := by
  letI := D.LB.pointGroup (𝟙 _ ≫ D.s)
  have h := D.hhom₁ (Spec (CommRingCat.of S')) (𝟙 _) (D.LA.one _) (D.LA.one _)
  rw [D.LA.one_mul] at h

  set u : SchemeHomOver (𝟙 _ ≫ D.s) D.g := ⟨pullback.lift (D.LA.one (𝟙 _ ≫ D.s)).1 (𝟙 _)
    (D.LA.one (𝟙 _ ≫ D.s)).2 ≫ D.φ₁, by rw [Category.assoc, D.hφ₁, ← Category.assoc, pullback.lift_snd]⟩
    with hu
  have h2 : u = u * u := Subtype.ext h
  have h3 : u = 1 := by
    have := congrArg (· * u⁻¹) h2
    simp at this
    exact this.symm
  exact congrArg Subtype.val h3

theorem σ_φ₂ : D.σ ≫ D.φ₂ = (D.LB.one (𝟙 _ ≫ D.s)).1 := by
  letI := D.LB.pointGroup (𝟙 _ ≫ D.s)
  have h := D.hhom₂ (Spec (CommRingCat.of S')) (𝟙 _) (D.LA.one _) (D.LA.one _)
  rw [D.LA.one_mul] at h
  set u : SchemeHomOver (𝟙 _ ≫ D.s) D.g := ⟨pullback.lift (D.LA.one (𝟙 _ ≫ D.s)).1 (𝟙 _)
    (D.LA.one (𝟙 _ ≫ D.s)).2 ≫ D.φ₂, by rw [Category.assoc, D.hφ₂, ← Category.assoc, pullback.lift_snd]⟩
    with hu
  have h2 : u = u * u := Subtype.ext h
  have h3 : u = 1 := by
    have := congrArg (· * u⁻¹) h2
    simp at this
    exact this.symm
  exact congrArg Subtype.val h3

theorem σ_δ : D.σ ≫ D.δ = D.σ ≫ D.ε :=
  D.comp_δ_eq_comp_ε_of D.σ (by rw [σ_φ₁, σ_φ₂])

section Thickening

variable {S'' : Type} [CommRing S''] (ψ : S' →+* S'')

abbrev jmap : pullback D.f (Spec.map (CommRingCat.ofHom ψ) ≫ D.s) ⟶ D.A' :=
  pullback.map D.f (Spec.map (CommRingCat.ofHom ψ) ≫ D.s) D.f D.s (𝟙 D.A) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
    (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id])

theorem pullbackTransition_fst : D.jmap ψ ≫ pullback.fst D.f D.s = pullback.fst _ _ := by
  dsimp only [jmap, pullback.map]
  rw [pullback.lift_fst, Category.comp_id]

theorem baseChangeMap_comp_projection : D.jmap ψ ≫ D.p = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ψ) := by
  dsimp only [jmap, p, pullback.map]
  rw [pullback.lift_snd]

theorem isPullback_pullbackTransition :
    IsPullback (D.jmap ψ) (pullback.snd D.f (Spec.map (CommRingCat.ofHom ψ) ≫ D.s)) D.p
      (Spec.map (CommRingCat.ofHom ψ)) := by
  have h : IsPullback (D.jmap ψ ≫ pullback.fst D.f D.s)
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom ψ) ≫ D.s)) D.f (Spec.map (CommRingCat.ofHom ψ) ≫ D.s) := by
    rw [pullbackTransition_fst]; exact IsPullback.of_hasPullback _ _
  exact h.of_right (D.baseChangeMap_comp_projection ψ) (IsPullback.of_hasPullback _ _)

theorem surjective_specMap (hψ : Function.Surjective ψ) (hnil : ∃ n : ℕ, RingHom.ker ψ ^ n = ⊥) :
    Surjective (Spec.map (CommRingCat.ofHom ψ)) := by
  refine ⟨fun x' => ?_⟩
  obtain ⟨n, hn⟩ := hnil
  let x : PrimeSpectrum S' := x'
  have hx : x ∈ Set.range (PrimeSpectrum.comap ψ) := by
    rw [range_comap_of_surjective _ _ hψ, PrimeSpectrum.mem_zeroLocus]
    intro a ha
    have han : a ^ n ∈ RingHom.ker ψ ^ n := Ideal.pow_mem_pow ha n
    rw [hn, Ideal.mem_bot] at han
    exact x.2.mem_of_pow_mem n (by rw [han]; exact zero_mem _)
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy⟩

theorem surjective_baseChangeMap_of_ker_nilpotent (hψ : Function.Surjective ψ) (hnil : ∃ n : ℕ, RingHom.ker ψ ^ n = ⊥) :
    Surjective (D.jmap ψ) :=
  haveI := surjective_specMap ψ hψ hnil
  MorphismProperty.of_isPullback (P := @Surjective) (D.isPullback_pullbackTransition ψ).flip inferInstance

theorem δ_base_eq (hψ : Function.Surjective ψ) (hnil : ∃ n : ℕ, RingHom.ker ψ ^ n = ⊥)
    (hred : D.jmap ψ ≫ D.φ₁ = D.jmap ψ ≫ D.φ₂) (a : D.A') : D.δ.base a = D.ε.base a := by
  haveI := D.surjective_baseChangeMap_of_ker_nilpotent ψ hψ hnil
  obtain ⟨a'', rfl⟩ := (D.jmap ψ).surjective a
  show (D.jmap ψ ≫ D.δ).base a'' = (D.jmap ψ ≫ D.ε).base a''
  rw [D.comp_δ_eq_comp_ε_of _ hred]

end Thickening

section Local

variable (𝔭 : PrimeSpectrum S')

abbrev Rp : Type := Localization.AtPrime 𝔭.asIdeal
abbrev lam : Spec (CommRingCat.of (Rp 𝔭)) ⟶ Spec (CommRingCat.of S') :=
  Spec.map (CommRingCat.ofHom (algebraMap S' (Rp 𝔭)))
abbrev Ap : Scheme.{0} := pullback D.p (lam 𝔭)
abbrev cp : D.Ap 𝔭 ⟶ D.A' := pullback.fst D.p (lam 𝔭)
abbrev pp : D.Ap 𝔭 ⟶ Spec (CommRingCat.of (Rp 𝔭)) := pullback.snd D.p (lam 𝔭)

theorem mem_range_lam_iff (q : PrimeSpectrum S') : q ∈ Set.range (lam 𝔭).base ↔ q ≤ 𝔭 := by
  have h := Set.ext_iff.mp (PrimeSpectrum.localization_comap_range (Rp 𝔭) 𝔭.asIdeal.primeCompl) q
  have h2 : q ∈ Set.range (lam 𝔭).base ↔ q ∈ Set.range (PrimeSpectrum.comap (algebraMap S' (Rp 𝔭))) :=
    Iff.rfl
  rw [h2, h, Set.mem_setOf_eq,
    show ((𝔭.asIdeal.primeCompl : Submonoid S') : Set S') = (𝔭.asIdeal : Set S')ᶜ from rfl,
    Set.disjoint_compl_left_iff_subset]
  rfl

theorem base_mem_of_isOpen {S'' : Type} [CommRing S''] (ψ : S' →+* S'') (hψ : Function.Surjective ψ)
    (hnil : ∃ n : ℕ, RingHom.ker ψ ^ n = ⊥) (hred : D.jmap ψ ≫ D.φ₁ = D.jmap ψ ≫ D.φ₂)
    (U : Set D.B) (hU : IsOpen U) (hb : (D.LB.one (𝟙 _)).1.base (D.s.base 𝔭) ∈ U) (a : D.Ap 𝔭) :
    (D.cp 𝔭 ≫ D.δ).base a ∈ U ∧ (D.cp 𝔭 ≫ D.ε).base a ∈ U := by
  set q : PrimeSpectrum S' := D.p.base ((D.cp 𝔭).base a) with hq
  have hq𝔭 : q ≤ 𝔭 := by
    have h1 : q = (lam 𝔭).base ((D.pp 𝔭).base a) := by
      show (D.cp 𝔭 ≫ D.p).base a = (D.pp 𝔭 ≫ lam 𝔭).base a
      rw [pullback.condition]
    exact (mem_range_lam_iff 𝔭 q).mp ⟨_, h1.symm⟩
  have hspec : q ⤳ 𝔭 := (PrimeSpectrum.le_iff_specializes q 𝔭).mp hq𝔭
  have hcont : Continuous fun x => (D.LB.one (𝟙 _)).1.base (D.s.base x) :=
    (D.LB.one (𝟙 _)).1.base.hom.continuous.comp D.s.base.hom.continuous
  have hmem : (D.LB.one (𝟙 _)).1.base (D.s.base q) ∈ U := (hspec.map hcont).mem_open hU hb
  have hε : (D.cp 𝔭 ≫ D.ε).base a = (D.LB.one (𝟙 _)).1.base (D.s.base q) := by
    rw [ε_eq]; rfl
  have hδ : (D.cp 𝔭 ≫ D.δ).base a = (D.cp 𝔭 ≫ D.ε).base a := by
    show D.δ.base ((D.cp 𝔭).base a) = D.ε.base ((D.cp 𝔭).base a)
    exact D.δ_base_eq ψ hψ hnil hred _
  rw [hδ, hε]
  exact ⟨hmem, hmem⟩

theorem bijective_primeBaseChange_appTop (hA : AbelianSchemePropertyBundle S D.f) :
    Function.Bijective (D.pp 𝔭).appTop := by
  haveI := hA.proper
  haveI := hA.smooth
  apply AlgebraicGeometry.bijective_appTop_of_isProper_of_flat_of_locallyOfFinitePresentation_of_isLocalRing

  set mk := Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Rp 𝔭)) with hmk
  let k : Type := IsLocalRing.ResidueField (Rp 𝔭)
  let ρ : S →+* k := (mk.comp (algebraMap S' (Rp 𝔭))).comp (Spec.preimage D.s).hom
  have sq1 := IsPullback.of_hasPullback (D.pp 𝔭) (Spec.map (CommRingCat.ofHom mk))
  have sq2 := IsPullback.of_hasPullback D.p (lam 𝔭)
  have sq3 := IsPullback.of_hasPullback D.f D.s
  have big := (sq1.paste_horiz sq2).paste_horiz sq3
  have hbot : (Spec.map (CommRingCat.ofHom mk) ≫ lam 𝔭) ≫ D.s = Spec.map (CommRingCat.ofHom ρ) := by
    rw [← Spec.map_preimage D.s, lam, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  rw [hbot] at big
  have hbij := GoodReductionJacobian.AbelianSchemePropertyBundle.bijective_appTop_fibre_of_isPullback hA ρ
    (pullback.snd (D.pp 𝔭) (Spec.map (CommRingCat.ofHom mk))) _ big
  have hiso : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom
  have := hbij.comp hiso
  have e : ⇑(ConcreteCategory.hom (Scheme.Hom.appTop (pullback.snd (D.pp 𝔭) (Spec.map (CommRingCat.ofHom mk))))) =
      ⇑(CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (pullback.snd (D.pp 𝔭) (Spec.map (CommRingCat.ofHom mk))))) ∘
        ⇑(CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom) := by
    ext x
    simp
    rfl
  rw [e]
  exact this

def σp : Spec (CommRingCat.of (Rp 𝔭)) ⟶ D.Ap 𝔭 :=
  pullback.lift (lam 𝔭 ≫ D.σ) (𝟙 _) (by rw [Category.assoc, σ_p, Category.comp_id, Category.id_comp])

@[scoped simp] theorem localizedSection_comp_localizationMap : D.σp 𝔭 ≫ D.cp 𝔭 = lam 𝔭 ≫ D.σ := pullback.lift_fst _ _ _
@[scoped simp] theorem localizedSection_comp_projection : D.σp 𝔭 ≫ D.pp 𝔭 = 𝟙 _ := pullback.lift_snd _ _ _

theorem σp_δ : D.σp 𝔭 ≫ D.cp 𝔭 ≫ D.δ = D.σp 𝔭 ≫ D.cp 𝔭 ≫ D.ε := by
  rw [← Category.assoc, localizedSection_comp_localizationMap, Category.assoc, σ_δ, ← Category.assoc, ← localizedSection_comp_localizationMap, Category.assoc]

theorem comp_difference_eq_comp_unit_at_prime (hA : AbelianSchemePropertyBundle S D.f) {S'' : Type} [CommRing S''] (ψ : S' →+* S'')
    (hψ : Function.Surjective ψ) (hnil : ∃ n : ℕ, RingHom.ker ψ ^ n = ⊥)
    (hred : D.jmap ψ ≫ D.φ₁ = D.jmap ψ ≫ D.φ₂) :
    D.cp 𝔭 ≫ D.δ = D.cp 𝔭 ≫ D.ε := by

  set b₀ : D.B := (D.LB.one (𝟙 _)).1.base (D.s.base 𝔭) with hb₀
  let 𝒲 := D.B.affineCover
  let i := 𝒲.idx b₀
  let w : 𝒲.X i ⟶ D.B := 𝒲.f i
  have hwopen : IsOpen (Set.range w.base) := w.isOpenEmbedding.isOpen_range
  have hb₀w : b₀ ∈ Set.range w.base := 𝒲.covers b₀
  have hr := fun a => D.base_mem_of_isOpen 𝔭 ψ hψ hnil hred _ hwopen hb₀w a
  have hδr : Set.range (D.cp 𝔭 ≫ D.δ).base ⊆ Set.range w.base := by
    rintro _ ⟨a, rfl⟩; exact (hr a).1
  have hεr : Set.range (D.cp 𝔭 ≫ D.ε).base ⊆ Set.range w.base := by
    rintro _ ⟨a, rfl⟩; exact (hr a).2
  let δ' := IsOpenImmersion.lift w (D.cp 𝔭 ≫ D.δ) hδr
  let ε' := IsOpenImmersion.lift w (D.cp 𝔭 ≫ D.ε) hεr
  have hδ' : δ' ≫ w = D.cp 𝔭 ≫ D.δ := IsOpenImmersion.lift_fac _ _ _
  have hε' : ε' ≫ w = D.cp 𝔭 ≫ D.ε := IsOpenImmersion.lift_fac _ _ _

  have hσ : D.σp 𝔭 ≫ δ' = D.σp 𝔭 ≫ ε' := by
    rw [← cancel_mono w, Category.assoc, Category.assoc, hδ', hε', σp_δ]

  have hbij := D.bijective_primeBaseChange_appTop 𝔭 hA
  have hsec : ∀ r, (D.σp 𝔭).appTop ((D.pp 𝔭).appTop r) = r := by
    intro r
    have h := Scheme.Hom.comp_appTop (D.σp 𝔭) (D.pp 𝔭)
    rw [localizedSection_comp_projection, Scheme.Hom.id_appTop] at h
    have := congrArg (fun φ => φ r) h
    simpa using this.symm
  have hc : ∀ (u : D.Ap 𝔭 ⟶ 𝒲.X i) (v), (D.σp 𝔭).appTop (u.appTop v) = (D.σp 𝔭 ≫ u).appTop v := by
    intro u v
    rw [Scheme.Hom.comp_appTop]
    rfl
  have happ : δ'.appTop = ε'.appTop := by
    apply CommRingCat.hom_ext
    ext v
    obtain ⟨r₁, hr₁⟩ := hbij.2 (δ'.appTop v)
    obtain ⟨r₂, hr₂⟩ := hbij.2 (ε'.appTop v)
    have h1 : (D.σp 𝔭).appTop (δ'.appTop v) = (D.σp 𝔭).appTop (ε'.appTop v) := by
      rw [hc, hc, hσ]
    have hw : r₁ = r₂ := by
      rw [← hr₁, ← hr₂, hsec, hsec] at h1
      exact h1
    exact hr₁.symm.trans (hw ▸ hr₂)
  have : δ' = ε' := ext_of_isAffine happ
  rw [← hδ', ← hε', this]

end Local

scoped instance flat_lam (𝔭 : PrimeSpectrum S') : Flat (lam 𝔭) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

theorem δ_eq_ε (hA : AbelianSchemePropertyBundle S D.f) {S'' : Type} [CommRing S''] (ψ : S' →+* S'')
    (hψ : Function.Surjective ψ) (hnil : ∃ n : ℕ, RingHom.ker ψ ^ n = ⊥)
    (hred : D.jmap ψ ≫ D.φ₁ = D.jmap ψ ≫ D.φ₂) : D.δ = D.ε := by
  let Y : PrimeSpectrum S' → Scheme.{0} := fun 𝔭 => D.Ap 𝔭
  let u : (∐ Y) ⟶ D.A' := Sigma.desc fun 𝔭 => D.cp 𝔭
  haveI : Flat u := inferInstance
  haveI : Surjective u := by
    apply Surjective.sigmaDesc_of_union_range_eq_univ
    refine Set.eq_univ_of_forall fun a => ?_
    refine Set.mem_iUnion.mpr ⟨D.p.base a, ?_⟩
    show a ∈ Set.range (pullback.fst D.p (lam (D.p.base a))).base
    rw [Scheme.Pullback.range_fst]
    exact (mem_range_lam_iff _ _).mpr le_rfl
  haveI : Epi u := Flat.epi_of_flat_of_surjective u
  rw [← cancel_epi u]
  apply Sigma.hom_ext
  intro 𝔭
  rw [← Category.assoc, ← Category.assoc, Sigma.ι_desc]
  exact D.comp_difference_eq_comp_unit_at_prime 𝔭 hA ψ hψ hnil hred

end HData
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker.HomSchemeUnramified.HData"
end HomSchemeUnramified
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker.HomSchemeUnramified.HData FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker.HomSchemeUnramified"
end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker.HomSchemeUnramified.HData FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker.HomSchemeUnramified"

open HomSchemeUnramified in
theorem solution
    (S : Type) [CommRing S] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (g : B ⟶ Spec (CommRingCat.of S))
    (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
    (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'') (hψ : Function.Surjective ψ)
    (hnil : ∃ n : ℕ, RingHom.ker ψ ^ n = ⊥)
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ₁ φ₂ : pullback f s ⟶ B) (hφ₁ : φ₁ ≫ g = pullback.snd f s ≫ s) (hφ₂ : φ₂ ≫ g = pullback.snd f s ≫ s)
    (hhom₁ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ₁ =
          (LB.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ₁, by rw [Category.assoc, hφ₁, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ₁, by rw [Category.assoc, hφ₁, ← Category.assoc, pullback.lift_snd]⟩).1)
    (hhom₂ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ₂ =
          (LB.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ₂, by rw [Category.assoc, hφ₂, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ₂, by rw [Category.assoc, hφ₂, ← Category.assoc, pullback.lift_snd]⟩).1)

    (hred : pullback.map f (Spec.map (CommRingCat.ofHom ψ) ≫ s) f s (𝟙 A) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]) ≫ φ₁ =
            pullback.map f (Spec.map (CommRingCat.ofHom ψ) ≫ s) f s (𝟙 A) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]) ≫ φ₂) :
    φ₁ = φ₂ := by
  let D : HomSchemeUnramified.HData S S' :=
    { A := A, B := B, f := f, g := g, LA := LA, LB := LB, s := s, φ₁ := φ₁, φ₂ := φ₂,
      hφ₁ := hφ₁, hφ₂ := hφ₂, hhom₁ := hhom₁, hhom₂ := hhom₂ }
  have h : D.δ = D.ε := D.δ_eq_ε hA ψ hψ hnil hred
  exact D.φ_eq_of_δ_eq_ε (Subtype.ext h)
end S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm
attribute [-simp] NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker
    (S : Type) [CommRing S] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (g : B ⟶ Spec (CommRingCat.of S))
    (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
    (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'') (hψ : Function.Surjective ψ)
    (hnil : ∃ n : ℕ, RingHom.ker ψ ^ n = ⊥)
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ₁ φ₂ : pullback f s ⟶ B) (hφ₁ : φ₁ ≫ g = pullback.snd f s ≫ s) (hφ₂ : φ₂ ≫ g = pullback.snd f s ≫ s)
    (hhom₁ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ₁ =
          (LB.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ₁, by rw [Category.assoc, hφ₁, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ₁, by rw [Category.assoc, hφ₁, ← Category.assoc, pullback.lift_snd]⟩).1)
    (hhom₂ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
        pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ₂ =
          (LB.mul (t' ≫ s)
            ⟨pullback.lift P.1 t' P.2 ≫ φ₂, by rw [Category.assoc, hφ₂, ← Category.assoc, pullback.lift_snd]⟩
            ⟨pullback.lift Q.1 t' Q.2 ≫ φ₂, by rw [Category.assoc, hφ₂, ← Category.assoc, pullback.lift_snd]⟩).1)

    (hred : pullback.map f (Spec.map (CommRingCat.ofHom ψ) ≫ s) f s (𝟙 A) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]) ≫ φ₁ =
            pullback.map f (Spec.map (CommRingCat.ofHom ψ) ≫ s) f s (𝟙 A) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]) ≫ φ₂) :
    φ₁ = φ₂ := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_hom_pullback_comp_eq_and_forall_pullbackMap_comp_eq_of_forall_spec_point

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace UnivMor

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc

variable {X Y B : Scheme.{u}} (f : X ⟶ B)

theorem map_map {W₁ W₂ W₃ : Scheme.{u}} (t₁ : W₁ ⟶ B) (t₂ : W₂ ⟶ B) (t₃ : W₃ ⟶ B)
    (c : W₁ ⟶ W₂) (d : W₂ ⟶ W₃)
    (h₁ : t₁ ≫ 𝟙 B = c ≫ t₂) (h₂ : t₂ ≫ 𝟙 B = d ≫ t₃) (h₃ : t₁ ≫ 𝟙 B = (c ≫ d) ≫ t₃) :
    pullback.map f t₁ f t₂ (𝟙 X) c (𝟙 B) (by rw [Category.comp_id, Category.id_comp]) h₁ ≫
      pullback.map f t₂ f t₃ (𝟙 X) d (𝟙 B) (by rw [Category.comp_id, Category.id_comp]) h₂ =
      pullback.map f t₁ f t₃ (𝟙 X) (c ≫ d) (𝟙 B) (by rw [Category.comp_id, Category.id_comp]) h₃ := by
  apply pullback.hom_ext <;> simp [pullback.map]

theorem map_eq_lift {W₁ W₂ : Scheme.{u}} (t₁ : W₁ ⟶ B) (t₂ : W₂ ⟶ B) (d : W₁ ⟶ W₂)
    (h : t₁ ≫ 𝟙 B = d ≫ t₂) (h' : pullback.fst f t₁ ≫ f = (pullback.snd f t₁ ≫ d) ≫ t₂) :
    pullback.map f t₁ f t₂ (𝟙 X) d (𝟙 B) (by rw [Category.comp_id, Category.id_comp]) h =
      pullback.lift (pullback.fst f t₁) (pullback.snd f t₁ ≫ d) h' := by
  apply pullback.hom_ext <;> simp [pullback.map]

theorem isPullback_map {W W' : Scheme.{u}} (t : W ⟶ B) (d : W' ⟶ W) (t' : W' ⟶ B) (hd : t' = d ≫ t)
    (h : t' ≫ 𝟙 B = d ≫ t) :
    IsPullback (pullback.map f t' f t (𝟙 X) d (𝟙 B) (by rw [Category.comp_id, Category.id_comp]) h)
      (pullback.snd f t') (pullback.snd f t) d := by
  refine IsPullback.of_right ?_ (by simp [pullback.map]) (IsPullback.of_hasPullback f t)
  have e : pullback.map f t' f t (𝟙 X) d (𝟙 B) (by rw [Category.comp_id, Category.id_comp]) h ≫ pullback.fst f t =
      pullback.fst f t' := by simp [pullback.map]
  rw [e, ← hd]
  exact IsPullback.of_hasPullback f t'

end UnivMor

open UnivMor

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc

set_option backward.defeqAttrib.useBackward true in
theorem solution
    (S : Type u) [CommRing S] {X Y M : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S)) (πM : M ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ Y), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πM)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πM),
        ∃ (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s), pt S' s φ hφ = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ φ' : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ') :
    ∃ Φ : pullback f πM ⟶ Y, Φ ≫ g = pullback.snd f πM ≫ πM ∧
      ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        pullback.map f s f πM (𝟙 X) (pt S' s φ hφ).1 (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s φ hφ).2]) ≫ Φ = φ := by
  classical

  have ptcongr : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
      (φ φ' : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
      φ = φ' → pt S' s φ hφ = pt S' s φ' hφ' := by
    rintro S' _ s φ φ' hφ hφ' rfl; rfl

  have hres : ∀ {W W' : Scheme.{u}} (t : W ⟶ Spec (CommRingCat.of S)) (t' : W' ⟶ Spec (CommRingCat.of S)) (d : W' ⟶ W)
      (h : t' ≫ 𝟙 _ = d ≫ t) (a : pullback f t ⟶ Y), a ≫ g = pullback.snd f t ≫ t →
      (pullback.map f t' f t (𝟙 X) d (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) h ≫ a) ≫ g = pullback.snd f t' ≫ t' := by
    intro W W' t t' d h a ha
    rw [Category.assoc, ha, ← Category.assoc, pullback.map, pullback.lift_snd, Category.assoc, ← h, Category.comp_id]

  have P0 : ∀ (S₀ : Type u) [CommRing S₀] (s₀ : Spec (CommRingCat.of S₀) ⟶ Spec (CommRingCat.of S))
      (φ₀ : pullback f s₀ ⟶ Y) (hφ₀ : φ₀ ≫ g = pullback.snd f s₀ ≫ s₀)
      (C : Type u) [CommRing C] (t : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of S))
      (d : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of S₀)) (hd : t ≫ 𝟙 _ = d ≫ s₀),
      (pt C t (pullback.map f t f s₀ (𝟙 X) d (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hd ≫ φ₀)
        (hres s₀ t d hd φ₀ hφ₀)).1 = d ≫ (pt S₀ s₀ φ₀ hφ₀).1 := by
    intro S₀ _ s₀ φ₀ hφ₀ C _ t d hd
    obtain ⟨ψ, hψ⟩ : ∃ ψ : S₀ →+* C, Spec.map (CommRingCat.ofHom ψ) = d :=
      ⟨(Spec.preimage d).hom, Spec.map_preimage d⟩
    subst hψ
    have hs : Spec.map (CommRingCat.ofHom ψ) ≫ s₀ = t := by rw [← hd, Category.comp_id]
    have hn := hnat S₀ C ψ s₀ t hs φ₀ hφ₀
    rw [← hn]
    congr 1

  have hex : ∀ i : M.affineCover.I₀, ∃ (φ : pullback f (M.affineCover.f i ≫ πM) ⟶ Y) (hφ : φ ≫ g = pullback.snd f (M.affineCover.f i ≫ πM) ≫ (M.affineCover.f i ≫ πM)),
      pt _ (M.affineCover.f i ≫ πM) φ hφ = ⟨M.affineCover.f i, rfl⟩ := fun i => hsurj _ (M.affineCover.f i ≫ πM) ⟨M.affineCover.f i, rfl⟩
  choose φ hφ hptφ using hex

  have P1 : ∀ (i : M.affineCover.I₀) (C : Type u) [CommRing C] (t : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of S))
      (d : Spec (CommRingCat.of C) ⟶ M.affineCover.X i) (hd : t ≫ 𝟙 _ = d ≫ (M.affineCover.f i ≫ πM)),
      (pt C t (pullback.map f t f (M.affineCover.f i ≫ πM) (𝟙 X) d (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hd ≫ φ i)
        (hres (M.affineCover.f i ≫ πM) t d hd (φ i) (hφ i))).1 = d ≫ M.affineCover.f i := by
    intro i C _ t d hd
    have h0 := P0 _ (M.affineCover.f i ≫ πM) (φ i) (hφ i) C t d hd
    exact h0.trans (congrArg (d ≫ ·) (congrArg Subtype.val (hptφ i)))

  have tV : ∀ j : M.affineCover.I₀, IsPullback ((Scheme.Pullback.openCoverOfRight M.affineCover f πM).f j) (pullback.snd f (M.affineCover.f j ≫ πM)) (pullback.snd f πM) (M.affineCover.f j) := fun j => by
    rw [Scheme.Pullback.openCoverOfRight_f]
    exact isPullback_map f πM (M.affineCover.f j) (M.affineCover.f j ≫ πM) rfl (Category.comp_id _)

  have hcompat : ∀ i j : M.affineCover.I₀, pullback.fst ((Scheme.Pullback.openCoverOfRight M.affineCover f πM).f i) ((Scheme.Pullback.openCoverOfRight M.affineCover f πM).f j) ≫ φ i = pullback.snd ((Scheme.Pullback.openCoverOfRight M.affineCover f πM).f i) ((Scheme.Pullback.openCoverOfRight M.affineCover f πM).f j) ≫ φ j := by
    intro i j
    have htQi : (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) ≫ 𝟙 _ = pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM) := Category.comp_id _
    have htQj : (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) ≫ 𝟙 _ = pullback.snd (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f j ≫ πM) := by
      rw [Category.comp_id, ← Category.assoc, pullback.condition, Category.assoc]

    have sqA : IsPullback (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f i ≫ πM) (𝟙 X) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQi) (pullback.snd f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))) (pullback.snd f (M.affineCover.f i ≫ πM)) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) :=
      isPullback_map f (M.affineCover.f i ≫ πM) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) rfl htQi
    have sbig : IsPullback (pullback.snd f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) ≫ pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f i ≫ πM) (𝟙 X) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQi) (M.affineCover.f j) (pullback.snd f (M.affineCover.f i ≫ πM) ≫ M.affineCover.f i) :=
      sqA.flip.paste_horiz (IsPullback.of_hasPullback (M.affineCover.f i) (M.affineCover.f j)).flip
    have e1 : (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f j ≫ πM) (𝟙 X) (pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQj) ≫ pullback.snd f (M.affineCover.f j ≫ πM) = pullback.snd f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) ≫ pullback.snd (M.affineCover.f i) (M.affineCover.f j) := by simp [pullback.map]
    have e3 : (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f j ≫ πM) (𝟙 X) (pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQj) ≫ (Scheme.Pullback.openCoverOfRight M.affineCover f πM).f j = (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f i ≫ πM) (𝟙 X) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQi) ≫ (Scheme.Pullback.openCoverOfRight M.affineCover f πM).f i := by
      apply pullback.hom_ext <;> simp [Scheme.Pullback.openCoverOfRight_f, pullback.map, pullback.condition]
    have sqQ : IsPullback (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f i ≫ πM) (𝟙 X) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQi) (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f j ≫ πM) (𝟙 X) (pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQj) ((Scheme.Pullback.openCoverOfRight M.affineCover f πM).f i) ((Scheme.Pullback.openCoverOfRight M.affineCover f πM).f j) := by
      have e2 : (Scheme.Pullback.openCoverOfRight M.affineCover f πM).f i ≫ pullback.snd f πM = pullback.snd f (M.affineCover.f i ≫ πM) ≫ M.affineCover.f i := by
        simp [Scheme.Pullback.openCoverOfRight_f, pullback.map]
      refine (IsPullback.of_right ?_ e3 (tV j).flip).flip
      erw [e1, e2]
      exact sbig

    have hQ : (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f i ≫ πM) (𝟙 X) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQi) ≫ φ i = (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f j ≫ πM) (𝟙 X) (pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQj) ≫ φ j := by
      apply Scheme.Cover.hom_ext (Scheme.Pullback.openCoverOfRight (pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)))
      intro k
      have hci : ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))) ≫ 𝟙 _ = ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ pullback.fst (M.affineCover.f i) (M.affineCover.f j)) ≫ (M.affineCover.f i ≫ πM) := by
        rw [Category.comp_id, Category.assoc]
      have hcj : ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))) ≫ 𝟙 _ = ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ pullback.snd (M.affineCover.f i) (M.affineCover.f j)) ≫ (M.affineCover.f j ≫ πM) := by
        rw [Category.comp_id, pullback.condition_assoc, Category.assoc]
      have hmid : pullback.map f ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))) f (M.affineCover.f i ≫ πM) (𝟙 X) ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hci ≫ φ i = pullback.map f ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))) f (M.affineCover.f j ≫ πM) (𝟙 X) ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hcj ≫ φ j := by
        apply hinj _ ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))) _ _ (hres (M.affineCover.f i ≫ πM) _ _ hci (φ i) (hφ i)) (hres (M.affineCover.f j ≫ πM) _ _ hcj (φ j) (hφ j))
        apply Subtype.ext
        erw [P1 i _ _ _ hci, P1 j _ _ _ hcj]
        erw [Category.assoc, Category.assoc, pullback.condition]
      have ei : (Scheme.Pullback.openCoverOfRight (pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))).f k ≫ (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f i ≫ πM) (𝟙 X) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQi) = pullback.map f ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))) f (M.affineCover.f i ≫ πM) (𝟙 X) ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hci := by
        apply pullback.hom_ext <;> simp [Scheme.Pullback.openCoverOfRight_f, pullback.map]
      have ej : (Scheme.Pullback.openCoverOfRight (pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))).f k ≫ (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f j ≫ πM) (𝟙 X) (pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQj) = pullback.map f ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM))) f (M.affineCover.f j ≫ πM) (𝟙 X) ((pullback (M.affineCover.f i) (M.affineCover.f j)).affineCover.f k ≫ pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hcj := by
        apply pullback.hom_ext <;> simp [Scheme.Pullback.openCoverOfRight_f, pullback.map]
      have ei' := congrArg (· ≫ φ i) ei
      have ej' := congrArg (· ≫ φ j) ej
      simp only [Category.assoc] at ei' ej'
      erw [ei', ej']
      exact hmid

    have a1 : sqQ.isoPullback.hom ≫ (pullback.fst _ _ ≫ φ i) = (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f i ≫ πM) (𝟙 X) (pullback.fst (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQi) ≫ φ i := by
      have := congrArg (· ≫ φ i) sqQ.isoPullback_hom_fst
      simpa only [Category.assoc] using this
    have a2 : sqQ.isoPullback.hom ≫ (pullback.snd _ _ ≫ φ j) = (pullback.map f (pullback.fst (M.affineCover.f i) (M.affineCover.f j) ≫ (M.affineCover.f i ≫ πM)) f (M.affineCover.f j ≫ πM) (𝟙 X) (pullback.snd (M.affineCover.f i) (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) htQj) ≫ φ j := by
      have := congrArg (· ≫ φ j) sqQ.isoPullback_hom_snd
      simpa only [Category.assoc] using this
    exact (cancel_epi sqQ.isoPullback.hom).mp (a1.trans (hQ.trans a2.symm))

  refine ⟨Scheme.Cover.glueMorphisms (Scheme.Pullback.openCoverOfRight M.affineCover f πM) φ hcompat, ?_, ?_⟩
  ·
    apply Scheme.Cover.hom_ext (Scheme.Pullback.openCoverOfRight M.affineCover f πM)
    intro i
    rw [← Category.assoc]
    erw [Scheme.Cover.ι_glueMorphisms, hφ i]
    simp [Scheme.Pullback.openCoverOfRight_f, pullback.map]
  · intro S' _ s φ₁ hφ₁
    apply Scheme.Cover.hom_ext (Scheme.Pullback.openCoverOfRight ((M.affineCover.pullback₁ (pt S' s φ₁ hφ₁).1).bind (fun j => ((M.affineCover.pullback₁ (pt S' s φ₁ hφ₁).1).X j).affineCover)) f s)
    rintro ⟨j, l⟩
    have hz : (pt S' s φ₁ hφ₁).1 ≫ πM = s := (pt S' s φ₁ hφ₁).2
    have hcd : ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ (pt S' s φ₁ hφ₁).1 = ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ M.affineCover.f j := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have hC : (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) ≫ 𝟙 _ = ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s := Category.comp_id _
    have hD : (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) ≫ 𝟙 _ = ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ (M.affineCover.f j ≫ πM) := by
      have e : ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ ((pt S' s φ₁ hφ₁).1 ≫ πM) = ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ (M.affineCover.f j ≫ πM) := by rw [← Category.assoc, hcd, Category.assoc]
      rw [Category.comp_id, ← e, hz]

    have hmid : pullback.map f (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) f (M.affineCover.f j ≫ πM) (𝟙 X) ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hD ≫ φ j = pullback.map f (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) f s (𝟙 X) ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hC ≫ φ₁ := by
      apply hinj _ (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) _ _ (hres (M.affineCover.f j ≫ πM) _ _ hD (φ j) (hφ j)) (hres s _ _ hC φ₁ hφ₁)
      apply Subtype.ext
      erw [P1 j _ _ _ hD, P0 S' s φ₁ hφ₁ _ _ _ hC]
      exact hcd.symm

    have eL : (Scheme.Pullback.openCoverOfRight ((M.affineCover.pullback₁ (pt S' s φ₁ hφ₁).1).bind (fun j => ((M.affineCover.pullback₁ (pt S' s φ₁ hφ₁).1).X j).affineCover)) f s).f ⟨j, l⟩ ≫ pullback.map f s f πM (𝟙 X) (pt S' s φ₁ hφ₁).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s φ₁ hφ₁).2]) = pullback.map f (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) f (M.affineCover.f j ≫ πM) (𝟙 X) ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hD ≫ (Scheme.Pullback.openCoverOfRight M.affineCover f πM).f j := by
      apply pullback.hom_ext <;>
        simp [Scheme.Pullback.openCoverOfRight_f, pullback.map, PreZeroHypercover.bind_f, Precoverage.ZeroHypercover.bind,
          pullback.condition]
    have eR : (Scheme.Pullback.openCoverOfRight ((M.affineCover.pullback₁ (pt S' s φ₁ hφ₁).1).bind (fun j => ((M.affineCover.pullback₁ (pt S' s φ₁ hφ₁).1).X j).affineCover)) f s).f ⟨j, l⟩ ≫ φ₁ = pullback.map f (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) f s (𝟙 X) ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hC ≫ φ₁ := rfl
    have s1 : (Scheme.Pullback.openCoverOfRight ((M.affineCover.pullback₁ (pt S' s φ₁ hφ₁).1).bind (fun j => ((M.affineCover.pullback₁ (pt S' s φ₁ hφ₁).1).X j).affineCover)) f s).f ⟨j, l⟩ ≫ (pullback.map f s f πM (𝟙 X) (pt S' s φ₁ hφ₁).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s φ₁ hφ₁).2]) ≫ Scheme.Cover.glueMorphisms (Scheme.Pullback.openCoverOfRight M.affineCover f πM) φ hcompat) = (pullback.map f (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) f (M.affineCover.f j ≫ πM) (𝟙 X) ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hD ≫ (Scheme.Pullback.openCoverOfRight M.affineCover f πM).f j) ≫ Scheme.Cover.glueMorphisms (Scheme.Pullback.openCoverOfRight M.affineCover f πM) φ hcompat :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Scheme.Cover.glueMorphisms (Scheme.Pullback.openCoverOfRight M.affineCover f πM) φ hcompat) eL)
    have s2 : (pullback.map f (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) f (M.affineCover.f j ≫ πM) (𝟙 X) ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hD ≫ (Scheme.Pullback.openCoverOfRight M.affineCover f πM).f j) ≫ Scheme.Cover.glueMorphisms (Scheme.Pullback.openCoverOfRight M.affineCover f πM) φ hcompat = pullback.map f (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) f (M.affineCover.f j ≫ πM) (𝟙 X) ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hD ≫ φ j :=
      (Category.assoc _ _ _).trans (congrArg (pullback.map f (((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.fst (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) ≫ s) f (M.affineCover.f j ≫ πM) (𝟙 X) ((pullback (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)).affineCover.f l ≫ pullback.snd (pt S' s φ₁ hφ₁).1 (M.affineCover.f j)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hD ≫ ·) (Scheme.Cover.ι_glueMorphisms (Scheme.Pullback.openCoverOfRight M.affineCover f πM) φ hcompat j))
    exact s1.trans (s2.trans (hmid.trans eR.symm))
end S_AlgebraicGeometry_exists_hom_pullback_comp_eq_and_forall_pullbackMap_comp_eq_of_forall_spec_point
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

theorem AlgebraicGeometry.exists_hom_pullback_comp_eq_and_forall_pullbackMap_comp_eq_of_forall_spec_point
    (S : Type u) [CommRing S] {X Y M : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S)) (πM : M ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ Y), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πM)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πM),
        ∃ (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s), pt S' s φ hφ = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ φ' : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ') :
    ∃ Φ : pullback f πM ⟶ Y, Φ ≫ g = pullback.snd f πM ≫ πM ∧
      ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        pullback.map f s f πM (𝟙 X) (pt S' s φ hφ).1 (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s φ hφ).2]) ≫ Φ = φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_hom_pullback_comp_eq_and_forall_pullbackMap_comp_eq_of_forall_spec_point.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_formallyUnramified_of_forall_specMap_comp_eq_imp_eq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace UnramCrit

variable {S : Type u} [CommRing S] {H : Scheme.{u}} (q : H ⟶ Spec (CommRingCat.of S))

theorem of_affine {V : Scheme.{u}} [IsAffine V] (ι : V ⟶ H) [Mono ι]
    (huniq : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S''), Function.Surjective ψ →
      RingHom.ker ψ ^ 2 = ⊥ →
      ∀ (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x₁ x₂ : Spec (CommRingCat.of S') ⟶ H),
        x₁ ≫ q = s → x₂ ≫ q = s →
        Spec.map (CommRingCat.ofHom ψ) ≫ x₁ = Spec.map (CommRingCat.ofHom ψ) ≫ x₂ → x₁ = x₂) :
    FormallyUnramified (ι ≫ q) := by
  rw [HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified)]
  let φ := (ι ≫ q).appTop
  letI : Algebra Γ(Spec (CommRingCat.of S), ⊤) Γ(V, ⊤) := φ.hom.toAlgebra
  show Algebra.FormallyUnramified Γ(Spec (CommRingCat.of S), ⊤) Γ(V, ⊤)
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B' _ _ I hI a₁ a₂ ha

  let x : (Γ(V, ⊤) →ₐ[Γ(Spec (CommRingCat.of S), ⊤)] B') → (Spec (CommRingCat.of B') ⟶ H) :=
    fun a => Spec.map (CommRingCat.ofHom a.toRingHom) ≫ V.isoSpec.inv ≫ ι
  let s : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec (CommRingCat.of S), ⊤) B')) ≫ (Spec (CommRingCat.of S)).isoSpec.inv
  have hx : ∀ a : Γ(V, ⊤) →ₐ[Γ(Spec (CommRingCat.of S), ⊤)] B', x a ≫ q = s := by
    intro a
    simp only [x, s, Category.assoc]
    rw [← Scheme.isoSpec_inv_naturality (ι ≫ q), ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext r
    change a.toRingHom (φ.hom r) = algebraMap _ B' r
    exact a.commutes r
  have hψ : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.mk I) ^ 2 = ⊥ := by rw [Ideal.mk_ker, hI]
  have hagree : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ x a₁ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ x a₂ := by
    simp only [x, ← Category.assoc, ← Spec.map_comp]
    congr 3
    ext r
    change Ideal.Quotient.mk I (a₁ r) = Ideal.Quotient.mk I (a₂ r)
    exact congrArg (fun h : Γ(V, ⊤) →ₐ[Γ(Spec (CommRingCat.of S), ⊤)] B' ⧸ I => h r) ha
  have hxx : x a₁ = x a₂ :=
    huniq B' (B' ⧸ I) (Ideal.Quotient.mk I) hψ hker s (x a₁) (x a₂) (hx a₁) (hx a₂) hagree
  have h2 : Spec.map (CommRingCat.ofHom a₁.toRingHom) = Spec.map (CommRingCat.ofHom a₂.toRingHom) := by
    simpa only [x, cancel_mono] using hxx
  have h3 := Spec.map_injective h2
  apply AlgHom.ext
  intro r
  exact congrArg (fun h : CommRingCat.of Γ(V, ⊤) ⟶ CommRingCat.of B' => h.hom r) h3

end UnramCrit

theorem solution
    {S : Type u} [CommRing S] {H : Scheme.{u}} (q : H ⟶ Spec (CommRingCat.of S))
    (huniq : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S''), Function.Surjective ψ →
      RingHom.ker ψ ^ 2 = ⊥ →
      ∀ (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x₁ x₂ : Spec (CommRingCat.of S') ⟶ H),
        x₁ ≫ q = s → x₂ ≫ q = s →
        Spec.map (CommRingCat.ofHom ψ) ≫ x₁ = Spec.map (CommRingCat.ofHom ψ) ≫ x₂ → x₁ = x₂) :
    FormallyUnramified q := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @FormallyUnramified) H.affineCover]
  intro i
  exact UnramCrit.of_affine q (H.affineCover.f i) huniq
end S_AlgebraicGeometry_formallyUnramified_of_forall_specMap_comp_eq_imp_eq
end FermatProofs
end
section

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.formallyUnramified_of_forall_specMap_comp_eq_imp_eq
    {S : Type u} [CommRing S] {H : Scheme.{u}} (q : H ⟶ Spec (CommRingCat.of S))
    (huniq : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S''), Function.Surjective ψ →
      RingHom.ker ψ ^ 2 = ⊥ →
      ∀ (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x₁ x₂ : Spec (CommRingCat.of S') ⟶ H),
        x₁ ≫ q = s → x₂ ≫ q = s →
        Spec.map (CommRingCat.ofHom ψ) ≫ x₁ = Spec.map (CommRingCat.ofHom ψ) ≫ x₂ → x₁ = x₂) :
    FormallyUnramified q := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_formallyUnramified_of_forall_specMap_comp_eq_imp_eq.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA
attribute [-instance] TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
attribute [-instance] AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap
attribute [-simp] AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian"
p2m_open "CategoryTheory.MonoidalCategory"

noncomputable section

namespace HomSchemeAsm

variable {S : Type} [CommRing S] {A B : Scheme.{0}}
  {f : A ⟶ Spec (CommRingCat.of S)} {g : B ⟶ Spec (CommRingCat.of S)}
  (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)

def IsHom {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) : Prop :=
  ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
    pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
      (LB.mul (t' ≫ s)
        ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1

def eA {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) : T ⟶ pullback f t :=
  pullback.lift (LA.one t).1 (𝟙 _) (by rw [Category.id_comp]; exact (LA.one t).2)

@[scoped simp] theorem pullbackUnitSection_fst {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) :
    eA LA t ≫ pullback.fst f t = (LA.one t).1 := pullback.lift_fst _ _ _

@[scoped simp] theorem pullbackUnitSection_snd {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) :
    eA LA t ≫ pullback.snd f t = 𝟙 _ := pullback.lift_snd _ _ _

theorem isHom_iff (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    IsHom LA LB s φ hφ ↔ eA LA s ≫ φ = (LB.one s).1 :=
  GoodReductionJacobian.RelativeGroupLaw.forall_mul_comp_eq_iff_one_comp_eq_of_abelianSchemePropertyBundle
    S f g LA LB hAc hBc hA hB S' s φ hφ

def compHom {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (t' : T' ⟶ Spec (CommRingCat.of S))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    letI := LB.pointGroup t
    letI := LB.pointGroup t'
    SchemeHomOver t g →* SchemeHomOver t' g :=
  letI := LB.pointGroup t
  letI := LB.pointGroup t'
  { toFun := schemeHomOverComp ψ hψ
    map_one' := LB.one_natural t t' ψ hψ
    map_mul' := LB.mul_natural t t' ψ hψ }

theorem comp_inv {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (t' : T' ⟶ Spec (CommRingCat.of S))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t g) :
    schemeHomOverComp ψ hψ (LB.inv t x) = LB.inv t' (schemeHomOverComp ψ hψ x) := by
  letI := LB.pointGroup t
  letI := LB.pointGroup t'
  exact map_inv (compHom LB t t' ψ hψ) x

theorem inv_one {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) : LB.inv t (LB.one t) = LB.one t := by
  letI := LB.pointGroup t
  exact _root_.inv_one

theorem mul_inv_self {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t g) :
    LB.mul t x (LB.inv t x) = LB.one t :=
  LB.mul_inv_cancel t x

section Retr

variable {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
  (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s)

def asPt : SchemeHomOver (pullback.snd f s ≫ s) g := ⟨φ, hφ⟩

def cst : SchemeHomOver (pullback.snd f s ≫ s) g :=
  ⟨pullback.snd f s ≫ eA LA s ≫ φ, by
    rw [Category.assoc, Category.assoc, hφ, ← Category.assoc (eA LA s), pullbackUnitSection_snd, Category.id_comp]⟩

def retr : pullback f s ⟶ B :=
  (LB.mul (pullback.snd f s ≫ s) (asPt s φ hφ) (LB.inv _ (cst LA s φ hφ))).1

theorem retr_w : retr LA LB s φ hφ ≫ g = pullback.snd f s ≫ s :=
  (LB.mul (pullback.snd f s ≫ s) (asPt s φ hφ) (LB.inv _ (cst LA s φ hφ))).2

theorem pullbackUnitSection_over : eA LA s ≫ (pullback.snd f s ≫ s) = s := by
  rw [← Category.assoc, pullbackUnitSection_snd, Category.id_comp]

theorem pullbackUnitSection_comp_retr_eq_one : eA LA s ≫ retr LA LB s φ hφ = (LB.one s).1 := by
  have key : schemeHomOverComp (eA LA s) (pullbackUnitSection_over LA s)
      (LB.mul (pullback.snd f s ≫ s) (asPt s φ hφ) (LB.inv _ (cst LA s φ hφ))) = LB.one s := by
    rw [LB.mul_natural, comp_inv]
    have hc : schemeHomOverComp (eA LA s) (pullbackUnitSection_over LA s) (cst LA s φ hφ) =
        schemeHomOverComp (eA LA s) (pullbackUnitSection_over LA s) (asPt s φ hφ) := by
      apply Subtype.ext
      simp only [schemeHomOverComp_coe, cst, asPt]
      rw [← Category.assoc, ← Category.assoc, pullbackUnitSection_snd, Category.id_comp]
    rw [hc, mul_inv_self]
  exact congrArg Subtype.val key

theorem retr_eq_self (h : eA LA s ≫ φ = (LB.one s).1) : retr LA LB s φ hφ = φ := by
  have hc : cst LA s φ hφ = LB.one (pullback.snd f s ≫ s) := by
    rw [← LB.one_natural s (pullback.snd f s ≫ s) (pullback.snd f s) rfl]
    apply Subtype.ext
    simp only [schemeHomOverComp_coe, cst]
    rw [h]
  show (LB.mul (pullback.snd f s ≫ s) (asPt s φ hφ) (LB.inv _ (cst LA s φ hφ))).1 = φ
  rw [hc, inv_one, LB.mul_one]
  rfl

end Retr

section BC

variable {S' S'' : Type} [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
  (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
  (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')

def bc : pullback f s'' ⟶ pullback f s :=
  pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
    (by rw [Category.assoc, hs]; exact pullback.condition)

theorem bc_w : bc ψ s s'' hs ≫ (pullback.snd f s ≫ s) = pullback.snd f s'' ≫ s'' := by
  rw [← Category.assoc, bc, pullback.lift_snd, Category.assoc, hs]

theorem specMap_comp_unitSection : Spec.map (CommRingCat.ofHom ψ) ≫ eA LA s = eA LA s'' ≫ bc ψ s s'' hs := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackUnitSection_fst, Category.assoc, bc, pullback.lift_fst, pullbackUnitSection_fst]
    exact congrArg Subtype.val (LA.one_natural s s'' (Spec.map (CommRingCat.ofHom ψ)) hs)
  · rw [Category.assoc, pullbackUnitSection_snd, Category.comp_id, Category.assoc, bc, pullback.lift_snd, ← Category.assoc, pullbackUnitSection_snd,
      Category.id_comp]

variable (φ : pullback f s ⟶ B)

theorem baseChangeMap_comp_over (hφ : φ ≫ g = pullback.snd f s ≫ s) : (bc ψ s s'' hs ≫ φ) ≫ g = pullback.snd f s'' ≫ s'' := by
  rw [Category.assoc, hφ, bc_w]

theorem baseChange_comp_retr (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    bc ψ s s'' hs ≫ retr LA LB s φ hφ = retr LA LB s'' (bc ψ s s'' hs ≫ φ) (baseChangeMap_comp_over ψ s s'' hs φ hφ) := by
  have key : schemeHomOverComp (bc ψ s s'' hs) (bc_w ψ s s'' hs)
      (LB.mul (pullback.snd f s ≫ s) (asPt s φ hφ) (LB.inv _ (cst LA s φ hφ))) =
      LB.mul (pullback.snd f s'' ≫ s'') (asPt s'' (bc ψ s s'' hs ≫ φ) (baseChangeMap_comp_over ψ s s'' hs φ hφ))
        (LB.inv _ (cst LA s'' (bc ψ s s'' hs ≫ φ) (baseChangeMap_comp_over ψ s s'' hs φ hφ))) := by
    rw [LB.mul_natural, comp_inv]
    have h1 : schemeHomOverComp (bc ψ s s'' hs) (bc_w ψ s s'' hs) (asPt s φ hφ) =
        asPt s'' (bc ψ s s'' hs ≫ φ) (baseChangeMap_comp_over ψ s s'' hs φ hφ) := Subtype.ext rfl
    have h2 : schemeHomOverComp (bc ψ s s'' hs) (bc_w ψ s s'' hs) (cst LA s φ hφ) =
        cst LA s'' (bc ψ s s'' hs ≫ φ) (baseChangeMap_comp_over ψ s s'' hs φ hφ) := by
      apply Subtype.ext
      simp only [schemeHomOverComp_coe, cst]
      rw [← Category.assoc (bc ψ s s'' hs), bc, pullback.lift_snd, Category.assoc,
        ← Category.assoc (Spec.map _), specMap_comp_unitSection LA ψ s s'' hs]
      simp only [bc, Category.assoc]
    rw [h1, h2]
  exact congrArg Subtype.val key

end BC

end HomSchemeAsm
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections.HomSchemeAsm"

namespace HomSchemeAsm

variable {S : Type} [CommRing S] {A B : Scheme.{0}}
  {f : A ⟶ Spec (CommRingCat.of S)} {g : B ⟶ Spec (CommRingCat.of S)}
  (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)

section Mor

variable {M : Scheme.{0}} (πM : M ⟶ Spec (CommRingCat.of S))
  (ptM : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πM)

def NatC : Prop :=
  ∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
    (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
    (ptM S'' s''
        (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
            (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
        (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (ptM S' s φ hφ).1

def SurjC : Prop :=
  ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πM),
    ∃ (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s), ptM S' s φ hφ = x

def InjC : Prop :=
  ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ φ' : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
    ptM S' s φ hφ = ptM S' s φ' hφ' → φ = φ'

def UnivC (Φ : pullback f πM ⟶ B) : Prop :=
  ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
    pullback.map f s f πM (𝟙 A) (ptM S' s φ hφ).1 (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (ptM S' s φ hφ).2]) ≫ Φ = φ

theorem morSchemePoint_congr {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    {φ φ' : pullback f s ⟶ B} (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s)
    (h : φ = φ') : ptM S' s φ hφ = ptM S' s φ' hφ' := by
  subst h; rfl

variable (Φ : pullback f πM ⟶ B)

def uM : M ⟶ B := eA LA πM ≫ Φ

def vM : M ⟶ B := (LB.one πM).1

theorem imageSection_comp_eq_structureMap (hΦ : Φ ≫ g = pullback.snd f πM ≫ πM) : uM LA πM Φ ≫ g = πM := by
  rw [uM, Category.assoc, hΦ, ← Category.assoc, pullbackUnitSection_snd, Category.id_comp]

theorem targetSection_comp_eq_structureMap : vM LB πM ≫ g = πM := (LB.one πM).2

theorem comp_morSchemeUnit_eq_one {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (x : SchemeHomOver s πM) : x.1 ≫ vM LB πM = (LB.one s).1 :=
  congrArg Subtype.val (LB.one_natural πM s x.1 x.2)

theorem comp_unitSection_eq_unitSection_comp_map {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (x : SchemeHomOver s πM) :
    x.1 ≫ eA LA πM = eA LA s ≫ pullback.map f s f πM (𝟙 A) x.1 (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, x.2]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackUnitSection_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackUnitSection_fst, Category.comp_id]
    exact congrArg Subtype.val (LA.one_natural πM s x.1 x.2)
  · rw [Category.assoc, pullbackUnitSection_snd, Category.comp_id, Category.assoc, pullback.lift_snd, ← Category.assoc, pullbackUnitSection_snd,
      Category.id_comp]

theorem morSchemePoint_comp_evalAtUnit (hU : UnivC πM ptM Φ) {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    (ptM S' s φ hφ).1 ≫ uM LA πM Φ = eA LA s ≫ φ := by
  rw [uM, ← Category.assoc, comp_unitSection_eq_unitSection_comp_map LA πM s (ptM S' s φ hφ), Category.assoc, hU S' s φ hφ]

variable {Z : Scheme.{0}} (j : Z ⟶ M)
  (hZ : ∀ {T' : Scheme.{0}} (ψ : T' ⟶ M), ψ ≫ uM LA πM Φ = ψ ≫ vM LB πM ↔ ∃ ψ' : T' ⟶ Z, ψ' ≫ j = ψ)

include hZ

theorem exists_lift (hU : UnivC πM ptM Φ) {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    ∃ w : Spec (CommRingCat.of S') ⟶ Z, w ≫ j = (ptM S' s (retr LA LB s φ hφ) (retr_w LA LB s φ hφ)).1 :=
  (hZ _).mp (by rw [morSchemePoint_comp_evalAtUnit LA πM ptM Φ hU, comp_morSchemeUnit_eq_one, pullbackUnitSection_comp_retr_eq_one])

def ptH (hU : UnivC πM ptM Φ) (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) : SchemeHomOver s (j ≫ πM) :=
  ⟨(exists_lift LA LB πM ptM Φ j hZ hU s φ hφ).choose, by
    rw [← Category.assoc, (exists_lift LA LB πM ptM Φ j hZ hU s φ hφ).choose_spec]
    exact (ptM S' s _ _).2⟩

theorem homSchemePoint_comp_inclusion (hU : UnivC πM ptM Φ) {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    (ptH LA LB πM ptM Φ j hZ hU S' s φ hφ).1 ≫ j = (ptM S' s (retr LA LB s φ hφ) (retr_w LA LB s φ hφ)).1 :=
  (exists_lift LA LB πM ptM Φ j hZ hU s φ hφ).choose_spec

theorem homSchemePoint_comp_inclusion_of_map_one (hU : UnivC πM ptM Φ) {S' : Type} [CommRing S']
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) (h1 : eA LA s ≫ φ = (LB.one s).1) :
    (ptH LA LB πM ptM Φ j hZ hU S' s φ hφ).1 ≫ j = (ptM S' s φ hφ).1 := by
  rw [homSchemePoint_comp_inclusion, morSchemePoint_congr πM ptM s (retr_w LA LB s φ hφ) hφ (retr_eq_self LA LB s φ hφ h1)]

theorem one_of_factor (hU : UnivC πM ptM Φ) {S' : Type} [CommRing S']
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s)
    (w : Spec (CommRingCat.of S') ⟶ Z) (hw : w ≫ j = (ptM S' s φ hφ).1) : eA LA s ≫ φ = (LB.one s).1 := by
  have h := (hZ (ptM S' s φ hφ).1).mpr ⟨w, hw⟩
  rwa [morSchemePoint_comp_evalAtUnit LA πM ptM Φ hU, comp_morSchemeUnit_eq_one] at h

end Mor
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections.HomSchemeAsm"

end HomSchemeAsm
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections.HomSchemeAsm"

namespace HomSchemeAsm

variable {S : Type} [CommRing S] {A B : Scheme.{0}}
  {f : A ⟶ Spec (CommRingCat.of S)} {g : B ⟶ Spec (CommRingCat.of S)}
  (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
  (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
  (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
  {M : Scheme.{0}} (πM : M ⟶ Spec (CommRingCat.of S))
  (ptM : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ : pullback f s ⟶ B), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πM)
  (Φ : pullback f πM ⟶ B) {Z : Scheme.{0}} (j : Z ⟶ M)
  (hZ : ∀ {T' : Scheme.{0}} (ψ : T' ⟶ M), ψ ≫ uM LA πM Φ = ψ ≫ vM LB πM ↔ ∃ ψ' : T' ⟶ Z, ψ' ≫ j = ψ)
  (hU : UnivC πM ptM Φ)

section Clauses

include hZ hU

theorem natH [Mono j] (hnat : NatC πM ptM)
    (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
    (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
    (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    (ptH LA LB πM ptM Φ j hZ hU S'' s'' (bc ψ s s'' hs ≫ φ) (baseChangeMap_comp_over ψ s s'' hs φ hφ)).1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (ptH LA LB πM ptM Φ j hZ hU S' s φ hφ).1 := by
  rw [← cancel_mono j, Category.assoc, homSchemePoint_comp_inclusion, homSchemePoint_comp_inclusion,
    ← hnat S' S'' ψ s s'' hs (retr LA LB s φ hφ) (retr_w LA LB s φ hφ)]
  exact congrArg Subtype.val
    (morSchemePoint_congr πM ptM s'' _ _ (baseChange_comp_retr LA LB ψ s s'' hs φ hφ).symm)

include hAc hBc hA hB

theorem surjH [Mono j] (hsurj : SurjC πM ptM)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (x : SchemeHomOver s (j ≫ πM)) :
    ∃ (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
      IsHom LA LB s φ hφ ∧ ptH LA LB πM ptM Φ j hZ hU S' s φ hφ = x := by
  obtain ⟨φ, hφ, hpt⟩ := hsurj S' s ⟨x.1 ≫ j, by rw [Category.assoc]; exact x.2⟩
  have h1 : eA LA s ≫ φ = (LB.one s).1 :=
    one_of_factor LA LB πM ptM Φ j hZ hU s φ hφ x.1 (by rw [hpt])
  refine ⟨φ, hφ, (isHom_iff LA LB hAc hBc hA hB s φ hφ).mpr h1, ?_⟩
  apply Subtype.ext
  rw [← cancel_mono j, homSchemePoint_comp_inclusion_of_map_one LA LB πM ptM Φ j hZ hU s φ hφ h1, hpt]

theorem injH [Mono j] (hinj : InjC πM ptM)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ φ' : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s)
    (h : IsHom LA LB s φ hφ) (h' : IsHom LA LB s φ' hφ')
    (he : ptH LA LB πM ptM Φ j hZ hU S' s φ hφ = ptH LA LB πM ptM Φ j hZ hU S' s φ' hφ') : φ = φ' := by
  have h1 := (isHom_iff LA LB hAc hBc hA hB s φ hφ).mp h
  have h1' := (isHom_iff LA LB hAc hBc hA hB s φ' hφ').mp h'
  apply hinj S' s φ φ' hφ hφ'
  apply Subtype.ext
  rw [← homSchemePoint_comp_inclusion_of_map_one LA LB πM ptM Φ j hZ hU s φ hφ h1, ← homSchemePoint_comp_inclusion_of_map_one LA LB πM ptM Φ j hZ hU s φ' hφ' h1',
    he]

theorem unramH [Mono j] (hnat : NatC πM ptM) (hsurj : SurjC πM ptM) (hinj : InjC πM ptM) :
    FormallyUnramified (j ≫ πM) := by
  apply AlgebraicGeometry.formallyUnramified_of_forall_specMap_comp_eq_imp_eq
  intro S' S'' _ _ ψ hψs hker s x₁ x₂ hx₁ hx₂ hagree
  obtain ⟨φ₁, hφ₁, hpt₁⟩ := hsurj S' s ⟨x₁ ≫ j, by rw [Category.assoc]; exact hx₁⟩
  obtain ⟨φ₂, hφ₂, hpt₂⟩ := hsurj S' s ⟨x₂ ≫ j, by rw [Category.assoc]; exact hx₂⟩
  have h1 : eA LA s ≫ φ₁ = (LB.one s).1 := one_of_factor LA LB πM ptM Φ j hZ hU s φ₁ hφ₁ x₁ (by rw [hpt₁])
  have h2 : eA LA s ≫ φ₂ = (LB.one s).1 := one_of_factor LA LB πM ptM Φ j hZ hU s φ₂ hφ₂ x₂ (by rw [hpt₂])
  have hom₁ := (isHom_iff LA LB hAc hBc hA hB s φ₁ hφ₁).mpr h1
  have hom₂ := (isHom_iff LA LB hAc hBc hA hB s φ₂ hφ₂).mpr h2

  have e1 : (ptM S'' (Spec.map (CommRingCat.ofHom ψ) ≫ s) (bc ψ s _ rfl ≫ φ₁) (baseChangeMap_comp_over ψ s _ rfl φ₁ hφ₁)).1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (ptM S' s φ₁ hφ₁).1 := hnat S' S'' ψ s _ rfl φ₁ hφ₁
  have e2 : (ptM S'' (Spec.map (CommRingCat.ofHom ψ) ≫ s) (bc ψ s _ rfl ≫ φ₂) (baseChangeMap_comp_over ψ s _ rfl φ₂ hφ₂)).1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (ptM S' s φ₂ hφ₂).1 := hnat S' S'' ψ s _ rfl φ₂ hφ₂
  have hbc : bc ψ s _ rfl ≫ φ₁ = bc ψ s _ rfl ≫ φ₂ := by
    apply hinj S'' (Spec.map (CommRingCat.ofHom ψ) ≫ s) _ _ (baseChangeMap_comp_over ψ s _ rfl φ₁ hφ₁) (baseChangeMap_comp_over ψ s _ rfl φ₂ hφ₂)
    apply Subtype.ext
    rw [e1, e2, hpt₁, hpt₂]
    show Spec.map (CommRingCat.ofHom ψ) ≫ x₁ ≫ j = Spec.map (CommRingCat.ofHom ψ) ≫ x₂ ≫ j
    rw [← Category.assoc, hagree, Category.assoc]
  have hm : pullback.map f (Spec.map (CommRingCat.ofHom ψ) ≫ s) f s (𝟙 A) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
      (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]) = bc ψ s _ rfl := by
    apply pullback.hom_ext
    · delta pullback.map
      rw [pullback.lift_fst, bc, pullback.lift_fst, Category.comp_id]
    · delta pullback.map
      rw [pullback.lift_snd, bc, pullback.lift_snd]
  have hred : pullback.map f (Spec.map (CommRingCat.ofHom ψ) ≫ s) f s (𝟙 A) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
        (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]) ≫ φ₁ =
      pullback.map f (Spec.map (CommRingCat.ofHom ψ) ≫ s) f s (𝟙 A) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
        (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]) ≫ φ₂ := by
    rw [hm]; exact hbc
  have hφeq : φ₁ = φ₂ :=
    GoodReductionJacobian.RelativeGroupLaw.eq_of_forall_mul_comp_eq_of_comp_eq_of_isNilpotent_ker
      S f g LA LB hAc hBc hA hB S' S'' ψ hψs ⟨2, hker⟩ s φ₁ φ₂ hφ₁ hφ₂ hom₁ hom₂ hred
  rw [← cancel_mono j]
  have e : (⟨x₁ ≫ j, by rw [Category.assoc]; exact hx₁⟩ : SchemeHomOver s πM) =
      ⟨x₂ ≫ j, by rw [Category.assoc]; exact hx₂⟩ := by
    rw [← hpt₁, ← hpt₂]; exact morSchemePoint_congr πM ptM s hφ₁ hφ₂ hφeq
  exact congrArg Subtype.val e

theorem piecesH [IsClosedImmersion j] (𝓛A : A.Modules) (𝓛B : B.Modules)
    (hpieces : ∀ Pℚ : Polynomial ℚ, ∃ U : M.Opens, IsClosed (U : Set M) ∧ QuasiCompact (U.ι ≫ πM) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          (Set.range (ptM S' s φ hφ).1.base ⊆ (U : Set M) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
                (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
                  (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛A ⊗ (Scheme.Modules.pullback φ).obj 𝓛B)) d) k sk : ℕ) : ℚ) = Pℚ.eval (d : ℚ)))
    (Pℚ : Polynomial ℚ) :
    ∃ U : Z.Opens, IsClosed (U : Set Z) ∧ QuasiCompact (U.ι ≫ j ≫ πM) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          IsHom LA LB s φ hφ →
          (Set.range (ptH LA LB πM ptM Φ j hZ hU S' s φ hφ).1.base ⊆ (U : Set Z) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
                (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
                  (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛A ⊗ (Scheme.Modules.pullback φ).obj 𝓛B)) d) k sk : ℕ) : ℚ) = Pℚ.eval (d : ℚ)) := by
  obtain ⟨U, hUc, hUqc, hU'⟩ := hpieces Pℚ
  refine ⟨j ⁻¹ᵁ U, hUc.preimage j.continuous, ?_, ?_⟩
  · haveI := hUqc
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    infer_instance
  · intro S' _ s φ hφ hhom
    have h1 := (isHom_iff LA LB hAc hBc hA hB s φ hφ).mp hhom
    rw [← hU' S' s φ hφ, ← homSchemePoint_comp_inclusion_of_map_one LA LB πM ptM Φ j hZ hU s φ hφ h1]
    constructor
    · rintro h _ ⟨y, rfl⟩
      have hy := h ⟨y, rfl⟩
      simpa using hy
    · rintro h _ ⟨y, rfl⟩
      have hy := h ⟨y, rfl⟩
      simpa using hy

end Clauses
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections.HomSchemeAsm"

end HomSchemeAsm
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections.HomSchemeAsm"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections.HomSchemeAsm"

theorem solution
    (S : Type) [CommRing S] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (g : B ⟶ Spec (CommRingCat.of S))
    (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
    (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    (𝓛A : A.Modules) (hA₁ : Scheme.Modules.IsInvertible 𝓛A) (hA₂ : Scheme.Modules.ClosedImmersionBySections 𝓛A f)
    (𝓛B : B.Modules) (hB₁ : Scheme.Modules.IsInvertible 𝓛B) (hB₂ : Scheme.Modules.ClosedImmersionBySections 𝓛B g) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ B), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πH),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
              (LB.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) ∧
          pt S' s φ hφ = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ φ' : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
        (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
              (LB.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) →
        (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ' =
              (LB.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ', by rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ', by rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd]⟩).1) →
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ') ∧
      IsSeparated πH ∧ LocallyOfFiniteType πH ∧ LocallyOfFinitePresentation πH ∧ FormallyUnramified πH ∧

      (∀ Pℚ : Polynomial ℚ, ∃ U : H.Opens, IsClosed (U : Set H) ∧ QuasiCompact (U.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
              (LB.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) →
          (Set.range (pt S' s φ hφ).1.base ⊆ (U : Set H) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
                (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
                  (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛A ⊗ (Scheme.Modules.pullback φ).obj 𝓛B)) d) k sk : ℕ) : ℚ) = Pℚ.eval (d : ℚ))) := by
  haveI : Smooth f := hA.smooth
  haveI : IsProper f := hA.proper
  haveI : Smooth g := hB.smooth
  haveI : IsProper g := hB.proper
  obtain ⟨M, πM, ptM, hnat, hsurj, hinj, hsep, hlfp, hpieces⟩ :=
    AlgebraicGeometry.exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat
      S f g 𝓛A hA₁ hA₂ 𝓛B hB₁ hB₂
  obtain ⟨Φ, hΦg, hU⟩ :=
    AlgebraicGeometry.exists_hom_pullback_comp_eq_and_forall_pullbackMap_comp_eq_of_forall_spec_point
      S f g πM ptM hnat hsurj hinj
  obtain ⟨Z, j, hjci, hjlfp, hZ⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_locallyOfFinitePresentation_iff_comp_eq_of_isSeparated g πM
      (HomSchemeAsm.uM LA πM Φ) (HomSchemeAsm.vM LB πM) (HomSchemeAsm.imageSection_comp_eq_structureMap LA πM Φ hΦg) (HomSchemeAsm.targetSection_comp_eq_structureMap LB πM)
  haveI := hjci
  haveI := hsep
  haveI := hlfp
  haveI : LocallyOfFinitePresentation j := hjlfp inferInstance
  refine ⟨Z, j ≫ πM, HomSchemeAsm.ptH LA LB πM ptM Φ j hZ hU, ?_, ?_, ?_, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact HomSchemeAsm.natH LA LB πM ptM Φ j hZ hU hnat
  · exact HomSchemeAsm.surjH LA LB hAc hBc hA hB πM ptM Φ j hZ hU hsurj
  · exact HomSchemeAsm.injH LA LB hAc hBc hA hB πM ptM Φ j hZ hU hinj
  · exact HomSchemeAsm.unramH LA LB hAc hBc hA hB πM ptM Φ j hZ hU hnat hsurj hinj
  · exact HomSchemeAsm.piecesH LA LB hAc hBc hA hB πM ptM Φ j hZ hU 𝓛A 𝓛B hpieces
end S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA
attribute [-instance] TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
attribute [-instance] AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap
attribute [-simp] AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open MonoidalCategory

theorem GoodReductionJacobian.RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections
    (S : Type) [CommRing S] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (g : B ⟶ Spec (CommRingCat.of S))
    (LA : RelativeGroupLaw S f) (LB : RelativeGroupLaw S g)
    (hAc : LA.IsCommutative) (hBc : LB.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) (hB : AbelianSchemePropertyBundle S g)
    (𝓛A : A.Modules) (hA₁ : Scheme.Modules.IsInvertible 𝓛A) (hA₂ : Scheme.Modules.ClosedImmersionBySections 𝓛A f)
    (𝓛B : B.Modules) (hB₁ : Scheme.Modules.IsInvertible 𝓛B) (hB₂ : Scheme.Modules.ClosedImmersionBySections 𝓛B g) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ B), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πH),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
              (LB.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) ∧
          pt S' s φ hφ = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ φ' : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
        (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
              (LB.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) →
        (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ' =
              (LB.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ', by rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ', by rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd]⟩).1) →
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ') ∧
      IsSeparated πH ∧ LocallyOfFiniteType πH ∧ LocallyOfFinitePresentation πH ∧ FormallyUnramified πH ∧

      (∀ Pℚ : Polynomial ℚ, ∃ U : H.Opens, IsClosed (U : Set H) ∧ QuasiCompact (U.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ : pullback f s ⟶ B) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver (t' ≫ s) f),
            pullback.lift (LA.mul (t' ≫ s) P Q).1 t' (LA.mul (t' ≫ s) P Q).2 ≫ φ =
              (LB.mul (t' ≫ s)
                ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
                ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1) →
          (Set.range (pt S' s φ hφ).1.base ⊆ (U : Set H) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
                (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
                  (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛A ⊗ (Scheme.Modules.pullback φ).obj 𝓛B)) d) k sk : ℕ) : ℚ) = Pℚ.eval (d : ℚ))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections.solution
end
