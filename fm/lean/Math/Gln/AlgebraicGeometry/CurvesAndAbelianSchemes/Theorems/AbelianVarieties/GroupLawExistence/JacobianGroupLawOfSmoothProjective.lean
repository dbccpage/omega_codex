import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.AdicThickening
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawLifting.JacobianNilpotentLiftLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianIdentityAtSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianGroupLawDeterminedByIdentity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianCommutativity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianAbelianSchemeFaithfullyFlatDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawExistence.JacobianAlgebraizationOfGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AdicCompletion.LocalAtMaximalIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Completion.AdicCompletionFaithfullyFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianGroupLawFinitelyGeneratedModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Subalgebras.LiftToLocalizationAway
section
namespace FermatProofs.S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper
attribute [-instance] AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
attribute [-instance] AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe
attribute [-simp] NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 800000

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen.GoodReductionJacobian NeronModelInfra"

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "AbelianSchemePropertyBundle schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_isPullback_of_isNilpotent_ker_of_isLocalRing RelativeGroupLaw.exists_one_eq_of_section RelativeGroupLaw.eq_of_one_eq_of_abelianSchemePropertyBundle AbelianSchemePropertyBundle.isCommutative RelativeGroupLaw.exists_one_eq_of_abelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat"
namespace TowerLaw
p2m_open "GoodReductionJacobian"

section Restrict

variable {T' T : Type u} [CommRing T'] [CommRing T] (π : T' →+* T)
  {A₀ A : Scheme.{u}} {f₀ : A₀ ⟶ Spec (CommRingCat.of T)} {f : A ⟶ Spec (CommRingCat.of T')}
  {g : A₀ ⟶ A} (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))

def pushPt {S : Scheme.{u}} {t : S ⟶ Spec (CommRingCat.of T)} (P : SchemeHomOver t f₀) :
    SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom π)) f :=
  ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩

def pullPt {S : Scheme.{u}} {t : S ⟶ Spec (CommRingCat.of T)}
    (Q : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom π)) f) : SchemeHomOver t f₀ :=
  ⟨hg.lift Q.1 t Q.2, hg.lift_snd _ _ _⟩

@[scoped simp] theorem pushPt_coe {S : Scheme.{u}} {t : S ⟶ Spec (CommRingCat.of T)} (P : SchemeHomOver t f₀) :
    (pushPt π hg P).1 = P.1 ≫ g := rfl

@[scoped simp] theorem pullPt_coe {S : Scheme.{u}} {t : S ⟶ Spec (CommRingCat.of T)}
    (Q : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom π)) f) :
    (pullPt π hg Q).1 = hg.lift Q.1 t Q.2 := rfl

@[scoped simp] theorem pullPt_pushPt {S : Scheme.{u}} {t : S ⟶ Spec (CommRingCat.of T)} (P : SchemeHomOver t f₀) :
    pullPt π hg (pushPt π hg P) = P := by
  apply Subtype.ext
  apply hg.hom_ext
  · rw [pullPt_coe, hg.lift_fst, pushPt_coe]
  · rw [pullPt_coe, hg.lift_snd, P.2]

@[scoped simp] theorem pushPt_pullPt {S : Scheme.{u}} {t : S ⟶ Spec (CommRingCat.of T)}
    (Q : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom π)) f) :
    pushPt π hg (pullPt π hg Q) = Q := by
  apply Subtype.ext
  rw [pushPt_coe, pullPt_coe, hg.lift_fst]

theorem pushPt_schemeHomOverComp {S S' : Scheme.{u}} {t : S ⟶ Spec (CommRingCat.of T)}
    {t' : S' ⟶ Spec (CommRingCat.of T)} (ψ : S' ⟶ S) (hψ : ψ ≫ t = t') (P : SchemeHomOver t f₀) :
    pushPt π hg (schemeHomOverComp ψ hψ P) =
      schemeHomOverComp ψ (by rw [← Category.assoc, hψ]) (pushPt π hg P) := by
  apply Subtype.ext
  simp only [pushPt_coe, schemeHomOverComp_coe, Category.assoc]

def restrict (M : RelativeGroupLaw T' f) : RelativeGroupLaw T f₀ where
  mul t x y := pullPt π hg (M.mul _ (pushPt π hg x) (pushPt π hg y))
  one t := pullPt π hg (M.one _)
  inv t x := pullPt π hg (M.inv _ (pushPt π hg x))
  mul_assoc t x y z := by simp only [pushPt_pullPt, M.mul_assoc]
  one_mul t x := by simp only [pushPt_pullPt, M.one_mul, pullPt_pushPt]
  mul_one t x := by simp only [pushPt_pullPt, M.mul_one, pullPt_pushPt]
  inv_mul_cancel t x := by simp only [pushPt_pullPt, M.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    apply Subtype.ext
    apply hg.hom_ext
    · rw [schemeHomOverComp_coe, pullPt_coe, pullPt_coe, Category.assoc, hg.lift_fst, hg.lift_fst]
      have h := congrArg Subtype.val
        (M.mul_natural (t ≫ Spec.map (CommRingCat.ofHom π)) (t' ≫ Spec.map (CommRingCat.ofHom π)) ψ
          (by rw [← Category.assoc, hψ]) (pushPt π hg x) (pushPt π hg y))
      rw [schemeHomOverComp_coe] at h
      rw [h, pushPt_schemeHomOverComp, pushPt_schemeHomOverComp]
    · rw [schemeHomOverComp_coe, pullPt_coe, pullPt_coe, Category.assoc, hg.lift_snd, hg.lift_snd]
      exact hψ

theorem restrict_mul_coe (M : RelativeGroupLaw T' f) {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T))
    (x y : SchemeHomOver t f₀) :
    ((restrict π hg M).mul t x y).1 ≫ g =
      (M.mul (t ≫ Spec.map (CommRingCat.ofHom π)) (pushPt π hg x) (pushPt π hg y)).1 :=
  hg.lift_fst _ _ _

theorem restrict_one_coe (M : RelativeGroupLaw T' f) {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of T)) :
    ((restrict π hg M).one t).1 ≫ g = (M.one (t ≫ Spec.map (CommRingCat.ofHom π))).1 :=
  hg.lift_fst _ _ _

end Restrict

section Connected

theorem exists_geomPoint {T : Type u} [CommRing T] (t : Spec (CommRingCat.of T)) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (g₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of T)),
      Set.range g₀.base = {t} := by
  let K : Type u := (Spec (CommRingCat.of T)).residueField t
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
      (Spec (CommRingCat.of T)).fromSpecResidueField t, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    have := Scheme.range_fromSpecResidueField (X := Spec (CommRingCat.of T)) t
    exact this ▸ Set.mem_range_self _
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of (AlgebraicClosure K))) := ⟨(default : PrimeSpectrum _)⟩
    refine ⟨x, ?_⟩
    rw [Scheme.Hom.comp_apply]
    have := Scheme.range_fromSpecResidueField (X := Spec (CommRingCat.of T)) t
    exact (this ▸ Set.mem_range_self _ : _ ∈ ({t} : Set _))

theorem univ_connected_of_abelianSchemePropertyBundle {k : Type u} [Field k] {X : Scheme.{u}} {h : X ⟶ Spec (CommRingCat.of k)}
    (hA : AbelianSchemePropertyBundle k h) : _root_.IsConnected (Set.univ : Set ↥X) := by
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨x₀⟩ : Nonempty (Spec (CommRingCat.of k)) := ⟨(default : PrimeSpectrum k)⟩
  have hc := hA.connectedFibres x₀
  rwa [show h.base ⁻¹' {x₀} = Set.univ from
    Set.eq_univ_of_forall fun y => @Subsingleton.elim _ hsub _ _] at hc

theorem univ_connected_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (hX : _root_.IsConnected (Set.univ : Set ↥X)) :
    _root_.IsConnected (Set.univ : Set ↥Y) := by
  have hsurj : Function.Surjective e.hom.base := fun y =>
    ⟨e.inv.base y, by
      have := congr_arg (fun h : Y ⟶ Y => h.base y) e.inv_hom_id
      simpa using this⟩
  rw [← hsurj.range_eq, ← Set.image_univ]
  exact hX.image _ e.hom.base.hom.continuous.continuousOn

theorem isConnected_fibre {R T k : Type u} [CommRing R] [CommRing T] [Field k] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) (ι : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (t : Spec (CommRingCat.of T)) (g₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of T))
    (hg₀ : Set.range g₀.base = {t})
    (huniv : _root_.IsConnected (Set.univ : Set ↥(pullback f (g₀ ≫ ι)))) :
    _root_.IsConnected ((pullback.snd f ι).base ⁻¹' {t}) := by
  have exists_place_above₆ : (pullback.snd f ι).base ⁻¹' {t}
      = Set.range (pullback.fst (pullback.snd f ι) g₀).base := by
    have := Scheme.Pullback.range_fst (pullback.snd f ι) g₀
    rw [hg₀] at this
    exact this.symm
  let e := pullbackLeftPullbackSndIso f ι g₀
  have hsurj : Function.Surjective e.inv.base := fun y =>
    ⟨e.hom.base y, by
      have := congr_arg (fun h : pullback (pullback.snd f ι) g₀ ⟶ _ => h.base y) e.hom_inv_id
      simpa using this⟩
  have hrange : Set.range (pullback.fst (pullback.snd f ι) g₀).base
      = (e.inv ≫ pullback.fst (pullback.snd f ι) g₀).base '' Set.univ := by
    rw [Set.image_univ]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨w, rfl⟩ := hsurj y
      exact ⟨w, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨e.inv.base w, (Scheme.Hom.comp_apply _ _ _).symm⟩
  rw [exists_place_above₆, hrange]
  exact huniv.image _ (e.inv ≫ pullback.fst (pullback.snd f ι) g₀).base.hom.continuous.continuousOn

end Connected

section Tower

variable {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
  (hs : Smooth f) (hp : IsProper f)
  (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
  (W : Set ↥(Spec (CommRingCat.of R)))
  (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
    Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
  (O' : Type u) [CommRing O'] [IsLocalRing O'] [IsNoetherianRing O'] (φ : R →+* O')
  (hφ : (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint O') ∈ W)

local notation "𝔪" => IsLocalRing.maximalIdeal O'
local notation "f′" => pullback.snd f (Spec.map (CommRingCat.ofHom φ))
local notation "Tq" n:arg => O' ⧸ IsLocalRing.maximalIdeal O' ^ (n + 1)
local notation "πq" n:arg => (Ideal.Quotient.factor
  (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) :
    IsLocalRing.maximalIdeal O' ^ (n + 1 + 1) ≤ IsLocalRing.maximalIdeal O' ^ (n + 1)))
local notation "Xq" n:arg => adicThickening (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n
local notation "fq" n:arg => adicThickeningToBase (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n
local notation "gq" n:arg => adicThickeningTransition (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n

theorem pow_ne_top (n : ℕ) : 𝔪 ^ (n + 1) ≠ ⊤ :=
  ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal O').ne_top (Ideal.pow_le_self n.succ_ne_zero)

scoped instance nontrivial_truncatedBase (n : ℕ) : Nontrivial (Tq n) :=
  Ideal.Quotient.nontrivial_iff.mpr (pow_ne_top O' n)

scoped instance isLocalRing_truncatedBase (n : ℕ) : IsLocalRing (Tq n) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

scoped instance isNoetherianRing_truncatedBase (n : ℕ) : IsNoetherianRing (Tq n) :=
  isNoetherianRing_of_surjective O' _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem isArtinianRing_truncatedBase (n : ℕ) : IsArtinianRing (Tq n) := by
  refine IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ ?_
  refine ⟨⟨inferInstance, Ideal.pow_le_self n.succ_ne_zero⟩, fun q hq hqle x hx => ?_⟩
  exact hq.1.mem_of_pow_mem (n + 1) (hq.2 (Ideal.pow_mem_pow hx (n + 1)))

theorem πq_surjective (n : ℕ) : Function.Surjective (πq n) :=
  Ideal.Quotient.factor_surjective _

theorem πq_ker_nilpotent (n : ℕ) : IsNilpotent (RingHom.ker (πq n)) := by
  refine ⟨2, ?_⟩
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.zero_eq_bot, eq_bot_iff,
    ← Ideal.map_quotient_self (𝔪 ^ (n + 1 + 1))]
  refine Ideal.map_mono ?_
  rw [← pow_mul]
  exact Ideal.pow_le_pow_right (by omega)

theorem isPullback_transition (n : ℕ) :
    IsPullback (gq n) (fq n) (fq (n + 1)) (Spec.map (CommRingCat.ofHom (πq n))) := by
  refine IsPullback.of_right (h₁₂ := adicThickeningι f′ 𝔪 (n + 1)) (v₁₃ := f′)
    (h₂₂ := adicThickeningBase 𝔪 (n + 1)) ?_ (adicThickeningTransition_toBase f′ 𝔪 n) ?_
  · rw [adicThickeningTransition_ι, adicThickeningBase_succ_comp]
    exact IsPullback.of_hasPullback f′ (adicThickeningBase 𝔪 n)
  · exact IsPullback.of_hasPullback f′ (adicThickeningBase 𝔪 (n + 1))

def eO : SchemeHomOver (𝟙 (Spec (CommRingCat.of O'))) f′ :=
  ⟨pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ e.1) (𝟙 _)
      (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]),
    pullback.lift_snd _ _ _⟩

@[scoped simp] theorem eO_coe : (eO f e O' φ).1 = pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ e.1) (𝟙 _)
      (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]) := rfl

def eq_ (n : ℕ) : SchemeHomOver (𝟙 (Spec (CommRingCat.of (Tq n)))) (fq n) :=
  ⟨pullback.lift (adicThickeningBase 𝔪 n ≫ (eO f e O' φ).1) (𝟙 _)
      (by rw [Category.assoc, (eO f e O' φ).2, Category.comp_id, Category.id_comp]),
    by rw [adicThickeningToBase_def]; exact pullback.lift_snd _ _ _⟩

theorem eq_coe_ι (n : ℕ) : (eq_ f e O' φ n).1 ≫ adicThickeningι f′ 𝔪 n = adicThickeningBase 𝔪 n ≫ (eO f e O' φ).1 := by
  rw [adicThickeningι_def]; exact pullback.lift_fst _ _ _

theorem eq_transition (n : ℕ) :
    (eq_ f e O' φ n).1 ≫ gq n = Spec.map (CommRingCat.ofHom (πq n)) ≫ (eq_ f e O' φ (n + 1)).1 := by
  have hP := isPullback_transition f O' φ n

  apply pullback.hom_ext
  · show _ ≫ adicThickeningι f′ 𝔪 (n + 1) = _ ≫ adicThickeningι f′ 𝔪 (n + 1)
    rw [Category.assoc, adicThickeningTransition_ι, eq_coe_ι, Category.assoc, eq_coe_ι, ← Category.assoc,
      adicThickeningBase_succ_comp]
  · show _ ≫ adicThickeningToBase f′ 𝔪 (n + 1) = _ ≫ adicThickeningToBase f′ 𝔪 (n + 1)
    rw [Category.assoc, adicThickeningTransition_toBase, ← Category.assoc, (eq_ f e O' φ n).2,
      Category.id_comp, Category.assoc, (eq_ f e O' φ (n + 1)).2, Category.comp_id]

include hs in
theorem smooth_truncatedFamily (n : ℕ) : Smooth (fq n) :=
  MorphismProperty.pullback_snd (P := @Smooth) _ _ (MorphismProperty.pullback_snd (P := @Smooth) _ _ hs)

include hp in
theorem isProper_truncatedFamily (n : ℕ) : IsProper (fq n) :=
  MorphismProperty.pullback_snd (P := @IsProper) _ _ (MorphismProperty.pullback_snd (P := @IsProper) _ _ hp)

theorem adicThickeningBase_apply (n : ℕ) (y : Spec (CommRingCat.of (Tq n))) :
    (adicThickeningBase 𝔪 n).base y = IsLocalRing.closedPoint O' := by
  haveI : IsLocalHom (Ideal.Quotient.mk (𝔪 ^ (n + 1))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hy : y = IsLocalRing.closedPoint (Tq n) := by

    apply PrimeSpectrum.ext
    refine ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le y.2.ne_top ?_).symm
    intro x hx

    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hxm : x ∈ 𝔪 := by
      by_contra h
      exact hx (((IsLocalRing.notMem_maximalIdeal.mp h).map (Ideal.Quotient.mk (𝔪 ^ (n + 1)))))
    have hnil : (Ideal.Quotient.mk (𝔪 ^ (n + 1)) x) ^ (n + 1) = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hxm _
    exact y.2.mem_of_pow_mem _ (hnil ▸ y.asIdeal.zero_mem)
  rw [hy]
  exact IsLocalRing.comap_closedPoint (Ideal.Quotient.mk (𝔪 ^ (n + 1)))

include hφ exists_place_above₆ in

theorem isConnected_fibre_truncatedFamily (n : ℕ) (t : Spec (CommRingCat.of (Tq n))) :
    _root_.IsConnected ((fq n).base ⁻¹' {t}) := by
  obtain ⟨k, _, _, g₀, hg₀⟩ := exists_geomPoint t

  have hW : Set.range ((g₀ ≫ adicThickeningBase 𝔪 n) ≫ Spec.map (CommRingCat.ofHom φ)).base ⊆ W := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, adicThickeningBase_apply]
    exact hφ
  have hA := exists_place_above₆ k _ hW
  have h1 := univ_connected_of_abelianSchemePropertyBundle hA
  have h2 := univ_connected_of_iso
    (pullbackLeftPullbackSndIso f (Spec.map (CommRingCat.ofHom φ)) (g₀ ≫ adicThickeningBase 𝔪 n)).symm h1
  rw [adicThickeningToBase_def]
  exact isConnected_fibre f′ (adicThickeningBase 𝔪 n) t g₀ hg₀ h2

include hs hp hφ exists_place_above₆ in

theorem exists_law_zero :
    ∃ L : RelativeGroupLaw (Tq 0) (fq 0), (L.one (𝟙 _)).1 = (eq_ f e O' φ 0).1 := by
  haveI hmax : (𝔪 ^ (0 + 1)).IsMaximal := by rw [zero_add, pow_one]; infer_instance
  letI instF : Field (Tq 0) := Ideal.Quotient.field _
  let k : Type u := AlgebraicClosure (Tq 0)

  let sbar : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Tq 0) k)) ≫ adicThickeningBase 𝔪 0 ≫
      Spec.map (CommRingCat.ofHom φ)
  have hW : Set.range sbar.base ⊆ W := by
    rintro _ ⟨x, rfl⟩
    simp only [sbar]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, adicThickeningBase_apply]
    exact hφ
  have hA := exists_place_above₆ k sbar hW
  obtain ⟨Lk⟩ := hA.hasGroupLaw

  let ek : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (pullback.snd f sbar) :=
    ⟨pullback.lift (sbar ≫ e.1) (𝟙 _) (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  obtain ⟨L', hL', -⟩ := RelativeGroupLaw.exists_one_eq_of_section Lk ek

  let c₁ : pullback f sbar ⟶ pullback f (Spec.map (CommRingCat.ofHom φ)) :=
    pullback.lift (pullback.fst f sbar)
      (pullback.snd f sbar ≫ Spec.map (CommRingCat.ofHom (algebraMap (Tq 0) k)) ≫ adicThickeningBase 𝔪 0)
      (by rw [pullback.condition]; simp only [sbar, Category.assoc])
  let c : pullback f sbar ⟶ Xq 0 :=
    pullback.lift c₁ (pullback.snd f sbar ≫ Spec.map (CommRingCat.ofHom (algebraMap (Tq 0) k)))
      (by simp only [c₁, pullback.lift_snd, Category.assoc])
  have hcι : c ≫ adicThickeningι f′ 𝔪 0 = c₁ := by
    rw [adicThickeningι_def]; exact pullback.lift_fst _ _ _
  have hcf : c ≫ fq 0 = pullback.snd f sbar ≫ Spec.map (CommRingCat.ofHom (algebraMap (Tq 0) k)) := by
    rw [adicThickeningToBase_def]; exact pullback.lift_snd _ _ _
  have norms_le_uniformBound : IsPullback (adicThickeningι f′ 𝔪 0 ≫ pullback.fst f (Spec.map (CommRingCat.ofHom φ))) (fq 0) f
      (adicThickeningBase 𝔪 0 ≫ Spec.map (CommRingCat.ofHom φ)) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback f′ (adicThickeningBase 𝔪 0))
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom φ)))
  have hc : IsPullback c (pullback.snd f sbar) (fq 0) (Spec.map (CommRingCat.ofHom (algebraMap (Tq 0) k))) := by
    refine IsPullback.of_right ?_ hcf norms_le_uniformBound
    have : c ≫ adicThickeningι f′ 𝔪 0 ≫ pullback.fst f (Spec.map (CommRingCat.ofHom φ)) = pullback.fst f sbar := by
      rw [← Category.assoc, hcι]; exact pullback.lift_fst _ _ _
    rw [this]
    exact IsPullback.of_hasPullback f sbar

  haveI : Module.FaithfullyFlat (Tq 0) k := inferInstance
  have he' : (L'.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ c =
      Spec.map (CommRingCat.ofHom (algebraMap (Tq 0) k)) ≫ (eq_ f e O' φ 0).1 := by
    rw [hL']
    apply pullback.hom_ext
    · show _ ≫ adicThickeningι f′ 𝔪 0 = _ ≫ adicThickeningι f′ 𝔪 0
      rw [Category.assoc, hcι, Category.assoc, eq_coe_ι]
      apply pullback.hom_ext
      · simp only [c₁, ek, Category.assoc, pullback.lift_fst, eO_coe, sbar]
      · simp only [c₁, ek, Category.assoc, pullback.lift_snd, eO_coe, pullback.lift_snd_assoc,
          Category.id_comp, Category.comp_id]
    · show _ ≫ fq 0 = _ ≫ fq 0
      rw [Category.assoc, hcf, ← Category.assoc, ek.2, Category.id_comp, Category.assoc, (eq_ f e O' φ 0).2,
        Category.comp_id]
  obtain ⟨L₀, hL₀⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_one_eq_of_abelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat
      k (fq 0) (eq_ f e O' φ 0) (pullback.snd f sbar) c hc hA L' he'
  exact ⟨L₀, hL₀⟩

include hs hp e hφ exists_place_above₆ in

theorem abelianSchemePropertyBundle_fq : ∀ n : ℕ, AbelianSchemePropertyBundle (Tq n) (fq n)
  | 0 => by
    obtain ⟨L₀, -⟩ := exists_law_zero f hs hp e W exists_place_above₆ O' φ hφ
    exact ⟨smooth_truncatedFamily f hs O' φ 0, isProper_truncatedFamily f hp O' φ 0, isConnected_fibre_truncatedFamily f W exists_place_above₆ O' φ hφ 0, ⟨L₀⟩⟩
  | n + 1 => by
    have h₀ := abelianSchemePropertyBundle_fq n
    obtain ⟨L₀⟩ := h₀.hasGroupLaw
    have hcomm : L₀.IsCommutative := AbelianSchemePropertyBundle.isCommutative h₀ L₀
    haveI := isArtinianRing_truncatedBase O' (n + 1)
    obtain ⟨L, _, hA, _⟩ :=
      RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_isPullback_of_isNilpotent_ker_of_isLocalRing
        (Tq (n + 1)) (Tq n) (πq n) (πq_surjective O' n) (πq_ker_nilpotent O' n) (fq n) L₀ hcomm h₀ (fq (n + 1))
        (smooth_truncatedFamily f hs O' φ (n + 1)) (isProper_truncatedFamily f hp O' φ (n + 1)) (gq n) (isPullback_transition f O' φ n)
    exact hA

include hs hp hφ exists_place_above₆ in
theorem main :
    ∃ L : ∀ n : ℕ, RelativeGroupLaw (Tq n) (fq n),
      (∀ n : ℕ, ((L n).one (𝟙 _)).1 ≫ adicThickeningι f′ 𝔪 n =
        adicThickeningBase 𝔪 n ≫
          pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ e.1) (𝟙 _)
            (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp])) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of (Tq n)))
        (P Q : SchemeHomOver t (fq n)),
        ((L n).mul t P Q).1 ≫ gq n =
          ((L (n + 1)).mul (t ≫ Spec.map (CommRingCat.ofHom (πq n)))
            ⟨P.1 ≫ gq n, by rw [Category.assoc, adicThickeningTransition_toBase, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ gq n, by rw [Category.assoc, adicThickeningTransition_toBase, ← Category.assoc, Q.2]⟩).1) := by
  have hA := abelianSchemePropertyBundle_fq f hs hp e W exists_place_above₆ O' φ hφ
  have hex : ∀ n : ℕ, ∃ L : RelativeGroupLaw (Tq n) (fq n), L.one (𝟙 _) = eq_ f e O' φ n := fun n => by
    obtain ⟨L₀⟩ := (hA n).hasGroupLaw
    obtain ⟨L, h, -⟩ := RelativeGroupLaw.exists_one_eq_of_section L₀ (eq_ f e O' φ n)
    exact ⟨L, h⟩
  choose L hL using hex
  refine ⟨L, fun n => ?_, fun n T t P Q => ?_⟩
  · rw [hL n, eq_coe_ι, eO_coe]
  · have key : restrict (πq n) (isPullback_transition f O' φ n) (L (n + 1)) = L n := by
      apply RelativeGroupLaw.eq_of_one_eq_of_abelianSchemePropertyBundle (hA n)
      rw [hL n]
      apply Subtype.ext
      apply (isPullback_transition f O' φ n).hom_ext
      · rw [restrict_one_coe, eq_transition]
        have h1 := congrArg Subtype.val ((L (n + 1)).one_natural (𝟙 _)
          (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (πq n))) (Spec.map (CommRingCat.ofHom (πq n)))
          (by rw [Category.comp_id, Category.id_comp]))
        rw [schemeHomOverComp_coe] at h1
        rw [← h1, hL (n + 1)]
      · rw [((restrict (πq n) (isPullback_transition f O' φ n) (L (n + 1))).one (𝟙 _)).2,
          (eq_ f e O' φ n).2]
    have hmul := restrict_mul_coe (πq n) (isPullback_transition f O' φ n) (L (n + 1)) t P Q
    rw [key] at hmul
    exact hmul

end Tower

end GoodReductionJacobian.TowerLaw
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen.GoodReductionJacobian.TowerLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen.GoodReductionJacobian.TowerLaw"

open GoodReductionJacobian.TowerLaw in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f)
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R))) (hW : IsClopen W)
    (hc : ∀ s : Spec (CommRingCat.of R), s ∈ W → _root_.IsConnected (f.base ⁻¹' {s}))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (O' : Type u) [CommRing O'] [IsLocalRing O'] [IsNoetherianRing O'] (φ : R →+* O')
    (hφ : (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint O') ∈ W) :
    ∃ L : ∀ n : ℕ, RelativeGroupLaw (O' ⧸ IsLocalRing.maximalIdeal O' ^ (n + 1))
        (adicThickeningToBase (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n),
      (∀ n : ℕ, ((L n).one (𝟙 _)).1 ≫
          adicThickeningι (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n =
        adicThickeningBase (IsLocalRing.maximalIdeal O') n ≫
          pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ e.1) (𝟙 _)
            (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp])) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of (O' ⧸ IsLocalRing.maximalIdeal O' ^ (n + 1))))
        (P Q : SchemeHomOver t (adicThickeningToBase (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n)),
        ((L n).mul t P Q).1 ≫ adicThickeningTransition (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n =
          ((L (n + 1)).mul (t ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
              (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) :
                IsLocalRing.maximalIdeal O' ^ (n + 1 + 1) ≤ IsLocalRing.maximalIdeal O' ^ (n + 1)))))
            ⟨P.1 ≫ adicThickeningTransition (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n, by
              rw [Category.assoc, adicThickeningTransition_toBase, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ adicThickeningTransition (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n, by
              rw [Category.assoc, adicThickeningTransition_toBase, ← Category.assoc, Q.2]⟩).1) :=
  main f hs hp e W exists_place_above₆ O' φ hφ
end S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper
attribute [-instance] AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
attribute [-instance] AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe
attribute [-simp] NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f)
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R))) (hW : IsClopen W)
    (hc : ∀ s : Spec (CommRingCat.of R), s ∈ W → _root_.IsConnected (f.base ⁻¹' {s}))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (O' : Type u) [CommRing O'] [IsLocalRing O'] [IsNoetherianRing O'] (φ : R →+* O')
    (hφ : (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint O') ∈ W) :
    ∃ L : ∀ n : ℕ, RelativeGroupLaw (O' ⧸ IsLocalRing.maximalIdeal O' ^ (n + 1))
        (adicThickeningToBase (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n),
      (∀ n : ℕ, ((L n).one (𝟙 _)).1 ≫
          adicThickeningι (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n =
        adicThickeningBase (IsLocalRing.maximalIdeal O') n ≫
          pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ e.1) (𝟙 _)
            (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp])) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of (O' ⧸ IsLocalRing.maximalIdeal O' ^ (n + 1))))
        (P Q : SchemeHomOver t (adicThickeningToBase (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n)),
        ((L n).mul t P Q).1 ≫ adicThickeningTransition (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n =
          ((L (n + 1)).mul (t ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
              (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) :
                IsLocalRing.maximalIdeal O' ^ (n + 1 + 1) ≤ IsLocalRing.maximalIdeal O' ^ (n + 1)))))
            ⟨P.1 ≫ adicThickeningTransition (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n, by
              rw [Category.assoc, adicThickeningTransition_toBase, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ adicThickeningTransition (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (IsLocalRing.maximalIdeal O') n, by
              rw [Category.assoc, adicThickeningTransition_toBase, ← Category.assoc, Q.2]⟩).1) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_baseChange_adicCompletion_one_eq_of_isNoetherianRing_of_isClopen
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper
attribute [-instance] AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
attribute [-instance] AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe
attribute [-simp] NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f)
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R))) (hW : IsClopen W)
    (hc : ∀ s : Spec (CommRingCat.of R), s ∈ W → _root_.IsConnected (f.base ⁻¹' {s}))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (s : Spec (CommRingCat.of R)) (hsW : s ∈ W) :
    ∃ L : RelativeGroupLaw (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime s.asIdeal)) (Localization.AtPrime s.asIdeal))
        (pullback.snd f (Spec.map (CommRingCat.ofHom
          ((algebraMap (Localization.AtPrime s.asIdeal)
              (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime s.asIdeal)) (Localization.AtPrime s.asIdeal))).comp
            (algebraMap R (Localization.AtPrime s.asIdeal)))))),
      (L.one (𝟙 _)).1 =
        pullback.lift (Spec.map (CommRingCat.ofHom
          ((algebraMap (Localization.AtPrime s.asIdeal)
              (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime s.asIdeal)) (Localization.AtPrime s.asIdeal))).comp
            (algebraMap R (Localization.AtPrime s.asIdeal)))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]) := by

  let O := Localization.AtPrime s.asIdeal
  let Oh := AdicCompletion (IsLocalRing.maximalIdeal O) O
  let cmp : R →+* Oh := (algebraMap O Oh).comp (algebraMap R O)

  obtain ⟨hnoeth, hloc, hmax, hcompl, hcomap, -⟩ :=
    AdicCompletion.isNoetherianRing_and_exists_isLocalRing_maximalIdeal_eq_map_of_isMaximal
      (C := O) (IsLocalRing.maximalIdeal O)
  haveI := hnoeth
  haveI := hloc
  haveI := hcompl

  have hφ : (Spec.map (CommRingCat.ofHom cmp)).base (IsLocalRing.closedPoint Oh) ∈ W := by
    have hpt : (Spec.map (CommRingCat.ofHom cmp)).base (IsLocalRing.closedPoint Oh) = s := by
      apply PrimeSpectrum.ext
      change ((IsLocalRing.closedPoint Oh).asIdeal.comap (CommRingCat.ofHom cmp).hom) = s.asIdeal
      rw [CommRingCat.hom_ofHom]
      change (IsLocalRing.maximalIdeal Oh).comap ((algebraMap O Oh).comp (algebraMap R O)) = s.asIdeal
      rw [← Ideal.comap_comap, hcomap]
      exact Localization.AtPrime.under_maximalIdeal (I := s.asIdeal)
    rw [hpt]
    exact hsW

  obtain ⟨Lfam, hone, hcompat⟩ :=
    GoodReductionJacobian.exists_forall_relativeGroupLaw_adicThickening_one_eq_of_isNoetherianRing_of_isClopen
      f hs hp N ι hι hιf e W hW hc exists_place_above₆ Oh cmp hφ

  letI : Algebra R Oh := cmp.toAlgebra
  have sq := AlgebraicGeometry.ProjSpace.isPullback_map R Oh N
  have halg : algebraMap R Oh = cmp := rfl
  let ιh : pullback f (Spec.map (CommRingCat.ofHom cmp)) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Oh) :=
    sq.lift (pullback.fst f _ ≫ ι) (pullback.snd f _)
      (by rw [Category.assoc, hιf, pullback.condition, halg])
  have hιh_map : ιh ≫ ProjSpace.map R Oh N = pullback.fst f _ ≫ ι := sq.lift_fst _ _ _
  have hιhf : ιh ≫ ProjSpace.π Oh N = pullback.snd f (Spec.map (CommRingCat.ofHom cmp)) := sq.lift_snd _ _ _
  have hιh : IsClosedImmersion ιh := by
    have big : IsPullback (pullback.fst f (Spec.map (CommRingCat.ofHom cmp))) (ιh ≫ ProjSpace.π Oh N)
        (ι ≫ ProjSpace.π R N) (Spec.map (CommRingCat.ofHom cmp)) := by
      rw [hιhf, hιf]
      exact IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom cmp))
    have top : IsPullback (pullback.fst f (Spec.map (CommRingCat.ofHom cmp))) ιh ι (ProjSpace.map R Oh N) :=
      IsPullback.of_bot big hιh_map.symm (halg ▸ sq)
    exact MorphismProperty.of_isPullback top hι

  obtain ⟨L', hL'⟩ :=
    GoodReductionJacobian.exists_relativeGroupLaw_one_eq_of_forall_relativeGroupLaw_adicThickening_of_isAdicComplete
      (IsLocalRing.maximalIdeal Oh) (pullback.snd f (Spec.map (CommRingCat.ofHom cmp))) N ιh hιh hιhf
      ⟨pullback.lift (Spec.map (CommRingCat.ofHom cmp) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]), pullback.lift_snd _ _ _⟩
      Lfam hone (fun n T t P Q => hcompat n t P Q)
  exact ⟨L', hL'⟩
end S_GoodReductionJacobian_exists_relativeGroupLaw_baseChange_adicCompletion_one_eq_of_isNoetherianRing_of_isClopen
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe
attribute [-simp] NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.exists_relativeGroupLaw_baseChange_adicCompletion_one_eq_of_isNoetherianRing_of_isClopen
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f)
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R))) (hW : IsClopen W)
    (hc : ∀ s : Spec (CommRingCat.of R), s ∈ W → _root_.IsConnected (f.base ⁻¹' {s}))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (s : Spec (CommRingCat.of R)) (hsW : s ∈ W) :
    ∃ L : RelativeGroupLaw (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime s.asIdeal)) (Localization.AtPrime s.asIdeal))
        (pullback.snd f (Spec.map (CommRingCat.ofHom
          ((algebraMap (Localization.AtPrime s.asIdeal)
              (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime s.asIdeal)) (Localization.AtPrime s.asIdeal))).comp
            (algebraMap R (Localization.AtPrime s.asIdeal)))))),
      (L.one (𝟙 _)).1 =
        pullback.lift (Spec.map (CommRingCat.ofHom
          ((algebraMap (Localization.AtPrime s.asIdeal)
              (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime s.asIdeal)) (Localization.AtPrime s.asIdeal))).comp
            (algebraMap R (Localization.AtPrime s.asIdeal)))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_baseChange_adicCompletion_one_eq_of_isNoetherianRing_of_isClopen.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_baseChange_localizationAtPrime_one_eq_of_isNoetherianRing_of_isClopen
attribute [-instance] AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe
attribute [-simp] NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_baseChange_localizationAtPrime_one_eq_of_isNoetherianRing_of_isClopen.GoodReductionJacobian NeronModelInfra"

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "AbelianSchemePropertyBundle RelativeGroupLaw exists_relativeGroupLaw_baseChange_adicCompletion_one_eq_of_isNoetherianRing_of_isClopen RelativeGroupLaw.exists_one_eq_of_abelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat"
namespace LLocalReduce
p2m_open "GoodReductionJacobian"

theorem exists_geomPoint {T : Type u} [CommRing T] (t : Spec (CommRingCat.of T)) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (g₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of T)),
      Set.range g₀.base = {t} := by
  let K : Type u := (Spec (CommRingCat.of T)).residueField t
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
      (Spec (CommRingCat.of T)).fromSpecResidueField t, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    have := Scheme.range_fromSpecResidueField (X := Spec (CommRingCat.of T)) t
    exact this ▸ Set.mem_range_self _
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of (AlgebraicClosure K))) := ⟨(default : PrimeSpectrum _)⟩
    refine ⟨x, ?_⟩
    rw [Scheme.Hom.comp_apply]
    have := Scheme.range_fromSpecResidueField (X := Spec (CommRingCat.of T)) t
    exact (this ▸ Set.mem_range_self _ : _ ∈ ({t} : Set _))

theorem isConnected_preimage_of_geomPoint {R T k : Type u} [CommRing R] [CommRing T] [Field k] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) (ι : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (t : Spec (CommRingCat.of T)) (g₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of T))
    (hg₀ : Set.range g₀.base = {t})
    (hA : AbelianSchemePropertyBundle k (pullback.snd f (g₀ ≫ ι))) :
    _root_.IsConnected ((pullback.snd f ι).base ⁻¹' {t}) := by

  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨x₀⟩ : Nonempty (Spec (CommRingCat.of k)) := ⟨(default : PrimeSpectrum k)⟩
  have huniv : _root_.IsConnected (Set.univ : Set ↥(pullback f (g₀ ≫ ι))) := by
    have h := hA.connectedFibres x₀
    rwa [show (pullback.snd f (g₀ ≫ ι)).base ⁻¹' {x₀} = Set.univ from
      Set.eq_univ_of_forall fun y => @Subsingleton.elim _ hsub _ _] at h

  have exists_place_above₆ : (pullback.snd f ι).base ⁻¹' {t}
      = Set.range (pullback.fst (pullback.snd f ι) g₀).base := by
    have := Scheme.Pullback.range_fst (pullback.snd f ι) g₀
    rw [hg₀] at this
    exact this.symm

  let e := pullbackLeftPullbackSndIso f ι g₀
  have hsurj : Function.Surjective e.inv.base := fun y =>
    ⟨e.hom.base y, by
      have := congr_arg (fun h : pullback (pullback.snd f ι) g₀ ⟶ _ => h.base y) e.hom_inv_id
      simpa using this⟩
  have hrange : Set.range (pullback.fst (pullback.snd f ι) g₀).base
      = (e.inv ≫ pullback.fst (pullback.snd f ι) g₀).base '' Set.univ := by
    rw [Set.image_univ]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨w, rfl⟩ := hsurj y
      exact ⟨w, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨e.inv.base w, (Scheme.Hom.comp_apply _ _ _).symm⟩
  rw [exists_place_above₆, hrange]
  exact huniv.image _ (e.inv ≫ pullback.fst (pullback.snd f ι) g₀).base.hom.continuous.continuousOn

theorem abelianSchemePropertyBundle_baseChange {R T : Type u} [CommRing R] [CommRing T] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) (hs : Smooth f) (hp : IsProper f)
    (W : Set ↥(Spec (CommRingCat.of R)))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (ι : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (hι : ∀ y, ι.base y ∈ W)
    (L : RelativeGroupLaw T (pullback.snd f ι)) :
    AbelianSchemePropertyBundle T (pullback.snd f ι) where
  smooth := MorphismProperty.pullback_snd (P := @Smooth) _ _ hs
  proper := MorphismProperty.pullback_snd (P := @IsProper) _ _ hp
  connectedFibres t := by
    obtain ⟨k, _, _, g₀, hg₀⟩ := exists_geomPoint t
    refine isConnected_preimage_of_geomPoint f ι t g₀ hg₀ (exists_place_above₆ k (g₀ ≫ ι) ?_)
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hι _
  hasGroupLaw := ⟨L⟩

theorem specMap_localizationAtPrime_mem {R : Type u} [CommRing R] (W : Set ↥(Spec (CommRingCat.of R)))
    (hW : IsOpen W) (s : Spec (CommRingCat.of R)) (hsW : s ∈ W)
    (y : Spec (CommRingCat.of (Localization.AtPrime s.asIdeal))) :
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime s.asIdeal)))).base y ∈ W := by
  have hy : PrimeSpectrum.comap (algebraMap R (Localization.AtPrime s.asIdeal)) y
      ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.AtPrime s.asIdeal))) := Set.mem_range_self _
  rw [PrimeSpectrum.localization_comap_range (Localization.AtPrime s.asIdeal) s.asIdeal.primeCompl] at hy
  have hle : PrimeSpectrum.comap (algebraMap R (Localization.AtPrime s.asIdeal)) y ≤ s := by
    intro x hx
    by_contra h
    exact Set.disjoint_left.mp hy h hx
  exact ((PrimeSpectrum.le_iff_specializes _ _).mp hle).mem_open hW hsW

theorem descend {R : Type u} [CommRing R] (S T : Type u) [CommRing S] [CommRing T] [Algebra S T]
    [Module.FaithfullyFlat S T] (φ : R →+* S) {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) (hs : Smooth f) (hp : IsProper f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R)))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (hφ : ∀ y, (Spec.map (CommRingCat.ofHom φ)).base y ∈ W)
    (L' : RelativeGroupLaw T (pullback.snd f (Spec.map (CommRingCat.ofHom ((algebraMap S T).comp φ)))))
    (hL' : (L'.one (𝟙 _)).1 =
      pullback.lift (Spec.map (CommRingCat.ofHom ((algebraMap S T).comp φ)) ≫ e.1) (𝟙 _)
        (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp])) :
    ∃ L : RelativeGroupLaw S (pullback.snd f (Spec.map (CommRingCat.ofHom φ))),
      (L.one (𝟙 _)).1 = pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ e.1) (𝟙 _)
        (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]) := by

  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫ Spec.map (CommRingCat.ofHom φ)
      = Spec.map (CommRingCat.ofHom ((algebraMap S T).comp φ)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]

  let c : pullback f (Spec.map (CommRingCat.ofHom ((algebraMap S T).comp φ)))
      ⟶ pullback f (Spec.map (CommRingCat.ofHom φ)) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)))
      (by rw [pullback.condition, Category.assoc, hcomp])
  have hc : IsPullback c (pullback.snd f (Spec.map (CommRingCat.ofHom ((algebraMap S T).comp φ))))
      (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (Spec.map (CommRingCat.ofHom (algebraMap S T))) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom φ)))
    rw [pullback.lift_fst, hcomp]
    exact IsPullback.of_hasPullback _ _

  have hι : ∀ y, (Spec.map (CommRingCat.ofHom ((algebraMap S T).comp φ))).base y ∈ W := by
    intro y
    rw [← hcomp, Scheme.Hom.comp_apply]
    exact hφ _
  have hA' := abelianSchemePropertyBundle_baseChange f hs hp W exists_place_above₆ _ hι L'

  let eS : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) :=
    ⟨pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ e.1) (𝟙 _)
        (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]),
      by rw [pullback.lift_snd]⟩
  have he' : (L'.one (𝟙 _)).1 ≫ c = Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫ eS.1 := by
    rw [hL']
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        ← Category.assoc, hcomp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.id_comp,
        Category.assoc, pullback.lift_snd, Category.comp_id]
  obtain ⟨L, hL⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_one_eq_of_abelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat
      T (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) eS
      (pullback.snd f (Spec.map (CommRingCat.ofHom ((algebraMap S T).comp φ)))) c hc hA' L' he'
  exact ⟨L, hL⟩

end GoodReductionJacobian.LLocalReduce

open GoodReductionJacobian.LLocalReduce in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f)
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R))) (hW : IsClopen W)
    (hc : ∀ s : Spec (CommRingCat.of R), s ∈ W → _root_.IsConnected (f.base ⁻¹' {s}))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (s : Spec (CommRingCat.of R)) (hsW : s ∈ W) :
    ∃ L : RelativeGroupLaw (Localization.AtPrime s.asIdeal)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime s.asIdeal))))),
      (L.one (𝟙 _)).1 =
        pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime s.asIdeal))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]) := by
  haveI : Module.FaithfullyFlat (Localization.AtPrime s.asIdeal)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime s.asIdeal)) (Localization.AtPrime s.asIdeal)) :=
    IsLocalRing.faithfullyFlat_adicCompletion_maximalIdeal _
  obtain ⟨L', hL'⟩ :=
    GoodReductionJacobian.exists_relativeGroupLaw_baseChange_adicCompletion_one_eq_of_isNoetherianRing_of_isClopen
      f hs hp N ι hι hιf e W hW hc exists_place_above₆ s hsW
  exact descend (Localization.AtPrime s.asIdeal)
    (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime s.asIdeal)) (Localization.AtPrime s.asIdeal))
    (algebraMap R (Localization.AtPrime s.asIdeal)) f hs hp e W exists_place_above₆
    (specMap_localizationAtPrime_mem W hW.isOpen s hsW) L' hL'
end S_GoodReductionJacobian_exists_relativeGroupLaw_baseChange_localizationAtPrime_one_eq_of_isNoetherianRing_of_isClopen
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe
attribute [-simp] NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.exists_relativeGroupLaw_baseChange_localizationAtPrime_one_eq_of_isNoetherianRing_of_isClopen
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f)
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R))) (hW : IsClopen W)
    (hc : ∀ s : Spec (CommRingCat.of R), s ∈ W → _root_.IsConnected (f.base ⁻¹' {s}))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (s : Spec (CommRingCat.of R)) (hsW : s ∈ W) :
    ∃ L : RelativeGroupLaw (Localization.AtPrime s.asIdeal)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime s.asIdeal))))),
      (L.one (𝟙 _)).1 =
        pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime s.asIdeal))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_baseChange_localizationAtPrime_one_eq_of_isNoetherianRing_of_isClopen.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_exists_away_relativeGroupLaw_baseChange_one_eq_of_isNoetherianRing_of_isClopen
attribute [-instance] AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc
attribute [-simp] AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase
attribute [-simp] AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val
attribute [-simp] AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace RelativeGroupLawTransport

section transport

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {fX : X ⟶ Spec (CommRingCat.of R)} {fY : Y ⟶ Spec (CommRingCat.of R)}
  (e : X ≅ Y) (he : e.hom ≫ fY = fX)

include he in
theorem inv_comp_eq : e.inv ≫ fX = fY := by
  rw [← he, Iso.inv_hom_id_assoc]

def toY {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t fX) : SchemeHomOver t fY :=
  ⟨x.1 ≫ e.hom, by rw [Category.assoc, he, x.2]⟩

def toX {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y : SchemeHomOver t fY) : SchemeHomOver t fX :=
  ⟨y.1 ≫ e.inv, by rw [Category.assoc, inv_comp_eq e he, y.2]⟩

@[scoped simp] theorem toY_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t fX) :
    (toY e he x).1 = x.1 ≫ e.hom := rfl
@[scoped simp] theorem toX_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y : SchemeHomOver t fY) :
    (toX e he y).1 = y.1 ≫ e.inv := rfl

@[scoped simp] theorem toY_toX {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y : SchemeHomOver t fY) :
    toY e he (toX e he y) = y := Subtype.ext (by simp)
@[scoped simp] theorem toX_toY {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t fX) :
    toX e he (toY e he x) = x := Subtype.ext (by simp)

theorem comp_toX {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (y : SchemeHomOver t fY) :
    schemeHomOverComp ψ hψ (toX e he y) = toX e he (schemeHomOverComp ψ hψ y) :=
  Subtype.ext (by simp [Category.assoc])

theorem comp_toY {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t fX) :
    schemeHomOverComp ψ hψ (toY e he x) = toY e he (schemeHomOverComp ψ hψ x) :=
  Subtype.ext (by simp [Category.assoc])

def transport (L : RelativeGroupLaw R fY) : RelativeGroupLaw R fX where
  mul t x y := toX e he (L.mul t (toY e he x) (toY e he y))
  one t := toX e he (L.one t)
  inv t x := toX e he (L.inv t (toY e he x))
  mul_assoc t x y z := by simp only [toY_toX, L.mul_assoc]
  one_mul t x := by simp only [toY_toX, L.one_mul, toX_toY]
  mul_one t x := by simp only [toY_toX, L.mul_one, toX_toY]
  inv_mul_cancel t x := by simp only [toY_toX, L.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    rw [comp_toX, L.mul_natural, comp_toY, comp_toY]

end transport

end RelativeGroupLawTransport
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_exists_away_relativeGroupLaw_baseChange_one_eq_of_isNoetherianRing_of_isClopen.RelativeGroupLawTransport"

open RelativeGroupLawTransport in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f)
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R))) (hW : IsClopen W)
    (hc : ∀ s : Spec (CommRingCat.of R), s ∈ W → _root_.IsConnected (f.base ⁻¹' {s}))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (s : Spec (CommRingCat.of R)) (hsW : s ∈ W) :
    ∃ (r : R), r ∉ s.asIdeal ∧
      ∃ L : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))),
        (L.one (𝟙 _)).1 = pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]) := by

  obtain ⟨Lp, -⟩ :=
    GoodReductionJacobian.exists_relativeGroupLaw_baseChange_localizationAtPrime_one_eq_of_isNoetherianRing_of_isClopen
      f hs hp N ι hι hιf e W hW hc exists_place_above₆ s hsW

  haveI := hs
  haveI := hp
  obtain ⟨T, hTfg, -, LT, -⟩ :=
    RelativeGroupLaw.exists_fg_subalgebra_relativeGroupLaw_pullback_snd_of_locallyOfFinitePresentation
      (A₀ := R) (A := Localization.AtPrime s.asIdeal) f Lp ∅

  obtain ⟨r, hr, ψₐ, -⟩ := Subalgebra.exists_algHom_localizationAway_forall_apply_eq_coe_of_fg s.asIdeal T hTfg
  let ψ : ↥T →+* Localization.Away r := ψₐ.toRingHom
  have hψ : ψ.comp (algebraMap R ↥T) = algebraMap R (Localization.Away r) := ψₐ.comp_algebraMap

  let Lψ := LT.baseChange (Spec.map (CommRingCat.ofHom ψ))
  have hcomp : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R ↥T)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  let d : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) ≅
      pullback (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R ↥T)))) (Spec.map (CommRingCat.ofHom ψ)) :=
    pullback.congrHom rfl hcomp.symm ≪≫
      (pullbackLeftPullbackSndIso f (Spec.map (CommRingCat.ofHom (algebraMap R ↥T))) (Spec.map (CommRingCat.ofHom ψ))).symm
  have hd : d.hom ≫ pullback.snd _ _ = pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) := by
    simp only [d, Iso.trans_hom, Iso.symm_hom, Category.assoc, pullbackLeftPullbackSndIso_inv_snd_snd]
    exact pullback.lift_snd _ _ _
  let Lr : RelativeGroupLaw (Localization.Away r)
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))) :=
    transport d hd Lψ

  let er : SchemeHomOver (𝟙 _) (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))) :=
    ⟨pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ e.1) (𝟙 _)
      (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]), pullback.lift_snd _ _ _⟩
  obtain ⟨L, hL, -⟩ := RelativeGroupLaw.exists_one_eq_of_section Lr er
  exact ⟨r, hr, L, by rw [hL]⟩
end S_GoodReductionJacobian_exists_away_relativeGroupLaw_baseChange_one_eq_of_isNoetherianRing_of_isClopen
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0
attribute [-simp] TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.exists_away_relativeGroupLaw_baseChange_one_eq_of_isNoetherianRing_of_isClopen
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f)
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (W : Set ↥(Spec (CommRingCat.of R))) (hW : IsClopen W)
    (hc : ∀ s : Spec (CommRingCat.of R), s ∈ W → _root_.IsConnected (f.base ⁻¹' {s}))
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      Set.range s.base ⊆ W → AbelianSchemePropertyBundle k (pullback.snd f s))
    (s : Spec (CommRingCat.of R)) (hsW : s ∈ W) :
    ∃ (r : R), r ∉ s.asIdeal ∧
      ∃ L : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))),
        (L.one (𝟙 _)).1 = pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_exists_away_relativeGroupLaw_baseChange_one_eq_of_isNoetherianRing_of_isClopen.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_of_forall_exists_away

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace GlueBody

section Sq

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable {ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)}
variable {A P : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of R)} {p₁ : P ⟶ A} {p₂ : P ⟶ Spec (CommRingCat.of R')}

def sqToBase (sq : IsPullback p₁ p₂ g ι) {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' p₂) : SchemeHomOver (t' ≫ ι) g :=
  ⟨x.1 ≫ p₁, by rw [Category.assoc, sq.w, ← Category.assoc, x.2]⟩

def sqOfBase (sq : IsPullback p₁ p₂ g ι) {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) g) : SchemeHomOver t' p₂ :=
  ⟨sq.lift y.1 t' y.2, sq.lift_snd _ _ _⟩

@[scoped simp] theorem sqToBase_coe (sq : IsPullback p₁ p₂ g ι) {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' p₂) : (sqToBase sq x).1 = x.1 ≫ p₁ := rfl

@[scoped simp] theorem sqOfBase_coe (sq : IsPullback p₁ p₂ g ι) {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) g) : (sqOfBase sq y).1 = sq.lift y.1 t' y.2 := rfl

@[scoped simp] theorem sqToBase_sqOfBase (sq : IsPullback p₁ p₂ g ι) {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) g) : sqToBase sq (sqOfBase sq y) = y :=
  Subtype.ext (sq.lift_fst _ _ _)

@[scoped simp] theorem sqOfBase_sqToBase (sq : IsPullback p₁ p₂ g ι) {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' p₂) : sqOfBase sq (sqToBase sq x) = x := by
  apply Subtype.ext
  apply sq.hom_ext
  · rw [sqOfBase_coe, IsPullback.lift_fst, sqToBase_coe]
  · rw [sqOfBase_coe, IsPullback.lift_snd]
    exact x.2.symm

theorem sqToBase_schemeHomOverComp (sq : IsPullback p₁ p₂ g ι) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R')) (t' : T' ⟶ Spec (CommRingCat.of R')) (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (x : SchemeHomOver t p₂) :
    sqToBase sq (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
      GoodReductionJacobian.schemeHomOverComp ψ (by rw [← Category.assoc, hψ]) (sqToBase sq x) :=
  Subtype.ext (Category.assoc _ _ _)

def baseChangeSq (sq : IsPullback p₁ p₂ g ι) (G : RelativeGroupLaw R g) : RelativeGroupLaw R' p₂ where
  mul t' x y := sqOfBase sq (G.mul _ (sqToBase sq x) (sqToBase sq y))
  one t' := sqOfBase sq (G.one _)
  inv t' x := sqOfBase sq (G.inv _ (sqToBase sq x))
  mul_assoc t' x y z := by
    simp only [sqToBase_sqOfBase, G.mul_assoc]
  one_mul t' x := by
    simp only [sqToBase_sqOfBase, G.one_mul, sqOfBase_sqToBase]
  mul_one t' x := by
    simp only [sqToBase_sqOfBase, G.mul_one, sqOfBase_sqToBase]
  inv_mul_cancel t' x := by
    simp only [sqToBase_sqOfBase, G.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    apply Subtype.ext
    apply sq.hom_ext
    · rw [GoodReductionJacobian.schemeHomOverComp_coe, sqOfBase_coe, sqOfBase_coe, Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
      have h := congrArg Subtype.val
        (G.mul_natural (t ≫ ι) (t' ≫ ι) ψ (by rw [← Category.assoc, hψ]) (sqToBase sq x) (sqToBase sq y))
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
      rw [h, ← sqToBase_schemeHomOverComp, ← sqToBase_schemeHomOverComp]
    · rw [GoodReductionJacobian.schemeHomOverComp_coe, sqOfBase_coe, sqOfBase_coe, Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd]
      exact hψ

@[scoped simp] theorem baseChangeSq_mul (sq : IsPullback p₁ p₂ g ι) (G : RelativeGroupLaw R g) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' p₂) :
    (baseChangeSq sq G).mul t' x y = sqOfBase sq (G.mul _ (sqToBase sq x) (sqToBase sq y)) := rfl

@[scoped simp] theorem baseChangeSq_one (sq : IsPullback p₁ p₂ g ι) (G : RelativeGroupLaw R g) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) : (baseChangeSq sq G).one t' = sqOfBase sq (G.one _) := rfl

end Sq

section Loc

variable {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))

abbrev ιA (r : R) : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))

theorem range_ιA (r : R) :
    Set.range (ιA r).base = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) := by
  rw [Spec.map_base]
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away r) r

theorem isUnit_algebraMap_away_mul_left (r s : R) : IsUnit (algebraMap R (Localization.Away (r * s)) r) :=
  isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r * s))

theorem isUnit_algebraMap_away_mul_right (r s : R) : IsUnit (algebraMap R (Localization.Away (r * s)) s) :=
  isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r * s))

def κfst (r s : R) : Spec (CommRingCat.of (Localization.Away (r * s))) ⟶ Spec (CommRingCat.of (Localization.Away r)) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift r (isUnit_algebraMap_away_mul_left r s)))

def κsnd (r s : R) : Spec (CommRingCat.of (Localization.Away (r * s))) ⟶ Spec (CommRingCat.of (Localization.Away s)) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift s (isUnit_algebraMap_away_mul_right r s)))

theorem κfst_ιA (r s : R) : κfst r s ≫ ιA r = ιA (r * s) := by
  rw [κfst, ιA, ιA, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]

theorem κsnd_ιA (r s : R) : κsnd r s ≫ ιA s = ιA (r * s) := by
  rw [κsnd, ιA, ιA, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]

variable (r q : R) (κ : Spec (CommRingCat.of (Localization.Away q)) ⟶ Spec (CommRingCat.of (Localization.Away r)))
  (hκ : κ ≫ ιA r = ιA q)

def mκ : pullback f (ιA q) ⟶ pullback f (ιA r) :=
  pullback.lift (pullback.fst f (ιA q)) (pullback.snd f (ιA q) ≫ κ) (by rw [Category.assoc, hκ]; exact pullback.condition)

@[scoped simp] theorem mκ_fst : mκ f r q κ hκ ≫ pullback.fst f (ιA r) = pullback.fst f (ιA q) := pullback.lift_fst _ _ _
@[scoped simp] theorem mκ_snd : mκ f r q κ hκ ≫ pullback.snd f (ιA r) = pullback.snd f (ιA q) ≫ κ := pullback.lift_snd _ _ _

theorem sqκ : IsPullback (mκ f r q κ hκ) (pullback.snd f (ιA q)) (pullback.snd f (ιA r)) κ := by
  refine IsPullback.of_right ?_ (mκ_snd f r q κ hκ) (IsPullback.of_hasPullback f (ιA r))
  rw [mκ_fst, hκ]
  exact IsPullback.of_hasPullback f (ιA q)

theorem sqA (r : R) : IsPullback (pullback.fst f (ιA r)) (pullback.snd f (ιA r)) f (ιA r) := IsPullback.of_hasPullback _ _

variable (Lr : RelativeGroupLaw (Localization.Away r) (pullback.snd f (ιA r)))

def locMul {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r)))
    (a b : SchemeHomOver (w ≫ ιA r) f) : SchemeHomOver (w ≫ ιA r) f :=
  sqToBase (sqA f r)
    (Lr.mul w (sqOfBase (sqA f r) a) (sqOfBase (sqA f r) b))

def locInv {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r)))
    (a : SchemeHomOver (w ≫ ιA r) f) : SchemeHomOver (w ≫ ιA r) f :=
  sqToBase (sqA f r) (Lr.inv w (sqOfBase (sqA f r) a))

def locOne {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r))) : SchemeHomOver (w ≫ ιA r) f :=
  sqToBase (sqA f r) (Lr.one w)

theorem locMul_assoc {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r)))
    (a b c : SchemeHomOver (w ≫ ιA r) f) :
    locMul f r Lr w (locMul f r Lr w a b) c = locMul f r Lr w a (locMul f r Lr w b c) := by
  simp only [locMul, sqOfBase_sqToBase, Lr.mul_assoc]

theorem locOne_mul {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r)))
    (a : SchemeHomOver (w ≫ ιA r) f) : locMul f r Lr w (locOne f r Lr w) a = a := by
  simp only [locMul, locOne, sqOfBase_sqToBase, Lr.one_mul,
    sqToBase_sqOfBase]

theorem locMul_one {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r)))
    (a : SchemeHomOver (w ≫ ιA r) f) : locMul f r Lr w a (locOne f r Lr w) = a := by
  simp only [locMul, locOne, sqOfBase_sqToBase, Lr.mul_one,
    sqToBase_sqOfBase]

theorem locInv_mul {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r)))
    (a : SchemeHomOver (w ≫ ιA r) f) : locMul f r Lr w (locInv f r Lr w a) a = locOne f r Lr w := by
  simp only [locMul, locInv, locOne, sqOfBase_sqToBase, Lr.inv_mul_cancel]

theorem locMul_coe_congr {W : Scheme.{u}} {w w' : W ⟶ Spec (CommRingCat.of (Localization.Away r))} (hw : w = w')
    {a b : SchemeHomOver (w ≫ ιA r) f} {a' b' : SchemeHomOver (w' ≫ ιA r) f} (ha : a.1 = a'.1) (hb : b.1 = b'.1) :
    (locMul f r Lr w a b).1 = (locMul f r Lr w' a' b').1 := by
  subst hw
  obtain rfl : a = a' := Subtype.ext ha
  obtain rfl : b = b' := Subtype.ext hb
  rfl

theorem locInv_coe_congr {W : Scheme.{u}} {w w' : W ⟶ Spec (CommRingCat.of (Localization.Away r))} (hw : w = w')
    {a : SchemeHomOver (w ≫ ιA r) f} {a' : SchemeHomOver (w' ≫ ιA r) f} (ha : a.1 = a'.1) :
    (locInv f r Lr w a).1 = (locInv f r Lr w' a').1 := by
  subst hw
  obtain rfl : a = a' := Subtype.ext ha
  rfl

theorem locOne_coe (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (hL : (Lr.one (𝟙 _)).1 = pullback.lift (ιA r ≫ e.1) (𝟙 _) (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]))
    {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r))) :
    (locOne f r Lr w).1 = w ≫ ιA r ≫ e.1 := by
  rw [locOne, sqToBase_coe,
    ← Lr.one_natural (𝟙 _) w w (Category.comp_id w), GoodReductionJacobian.schemeHomOverComp_coe, hL,
    Category.assoc, pullback.lift_fst]

theorem schemeHomOverComp_baseChangePointOfBase {W W' : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r)))
    (θ : W' ⟶ W) (a : SchemeHomOver (w ≫ ιA r) f) (h : (θ ≫ a.1) ≫ f = (θ ≫ w) ≫ ιA r) :
    GoodReductionJacobian.schemeHomOverComp θ rfl (sqOfBase (sqA f r) a) =
      sqOfBase (sqA f r) (t' := θ ≫ w) ⟨θ ≫ a.1, h⟩ := by
  apply Subtype.ext
  apply (sqA f r).hom_ext
  · rw [GoodReductionJacobian.schemeHomOverComp_coe, sqOfBase_coe,
      sqOfBase_coe, Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
  · rw [GoodReductionJacobian.schemeHomOverComp_coe, sqOfBase_coe,
      sqOfBase_coe, Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd]

theorem locMul_comp {W W' : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r))) (θ : W' ⟶ W)
    (a b : SchemeHomOver (w ≫ ιA r) f) (ha : (θ ≫ a.1) ≫ f = (θ ≫ w) ≫ ιA r) (hb : (θ ≫ b.1) ≫ f = (θ ≫ w) ≫ ιA r) :
    θ ≫ (locMul f r Lr w a b).1 = (locMul f r Lr (θ ≫ w) ⟨θ ≫ a.1, ha⟩ ⟨θ ≫ b.1, hb⟩).1 := by
  have h := congrArg Subtype.val (Lr.mul_natural w (θ ≫ w) θ rfl
    (sqOfBase (sqA f r) a) (sqOfBase (sqA f r) b))
  rw [GoodReductionJacobian.schemeHomOverComp_coe, schemeHomOverComp_baseChangePointOfBase f r w θ a ha,
    schemeHomOverComp_baseChangePointOfBase f r w θ b hb] at h
  rw [locMul, locMul, sqToBase_coe, sqToBase_coe,
    ← Category.assoc, h]

theorem locInv_comp {W W' : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of (Localization.Away r))) (θ : W' ⟶ W)
    (a : SchemeHomOver (w ≫ ιA r) f) (ha : (θ ≫ a.1) ≫ f = (θ ≫ w) ≫ ιA r) :
    θ ≫ (locInv f r Lr w a).1 = (locInv f r Lr (θ ≫ w) ⟨θ ≫ a.1, ha⟩).1 := by

  set u := GoodReductionJacobian.schemeHomOverComp θ rfl (Lr.inv w (sqOfBase (sqA f r) a)) with hu
  set v := GoodReductionJacobian.schemeHomOverComp θ rfl (sqOfBase (sqA f r) a) with hv
  have h1 : Lr.mul (θ ≫ w) u v = Lr.one (θ ≫ w) := by
    rw [hu, hv, ← Lr.mul_natural, Lr.inv_mul_cancel, Lr.one_natural]
  have key : u = Lr.inv (θ ≫ w) v := by
    letI := Lr.pointGroup (θ ≫ w)
    exact eq_inv_of_mul_eq_one_left h1
  rw [hv, schemeHomOverComp_baseChangePointOfBase f r w θ a ha] at key
  rw [locInv, locInv, sqToBase_coe, sqToBase_coe, ← Category.assoc, ← key, hu,
    GoodReductionJacobian.schemeHomOverComp_coe]

end Loc

section Overlap

variable {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
  (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
variable (r q : R) (κ : Spec (CommRingCat.of (Localization.Away q)) ⟶ Spec (CommRingCat.of (Localization.Away r)))
  (hκ : κ ≫ ιA r = ιA q) (Lr : RelativeGroupLaw (Localization.Away r) (pullback.snd f (ιA r)))

def lawκ : RelativeGroupLaw (Localization.Away q) (pullback.snd f (ιA q)) := baseChangeSq (sqκ f r q κ hκ) Lr

theorem lawκ_one_coe_fst
    (hL : (Lr.one (𝟙 _)).1 = pullback.lift (ιA r ≫ e.1) (𝟙 _) (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp])) :
    ((lawκ f r q κ hκ Lr).one (𝟙 _)).1 ≫ pullback.fst f (ιA q) = ιA q ≫ e.1 := by
  rw [lawκ, baseChangeSq_one, sqOfBase_coe, ← mκ_fst f r q κ hκ, ← Category.assoc, IsPullback.lift_fst,
    ← Lr.one_natural (𝟙 _) (𝟙 _ ≫ κ) (𝟙 _ ≫ κ) (Category.comp_id _), GoodReductionJacobian.schemeHomOverComp_coe, hL,
    Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc, hκ]

theorem lawκ_mul_coe_fst {W : Scheme.{u}} (u : W ⟶ Spec (CommRingCat.of (Localization.Away q)))
    (X Y : SchemeHomOver u (pullback.snd f (ιA q)))
    (a b : SchemeHomOver ((u ≫ κ) ≫ ιA r) f) (ha : X.1 ≫ pullback.fst f (ιA q) = a.1) (hb : Y.1 ≫ pullback.fst f (ιA q) = b.1) :
    ((lawκ f r q κ hκ Lr).mul u X Y).1 ≫ pullback.fst f (ιA q) = (locMul f r Lr (u ≫ κ) a b).1 := by
  have hX : sqToBase (sqκ f r q κ hκ) X = sqOfBase (sqA f r) a := by
    apply Subtype.ext; apply (sqA f r).hom_ext
    · rw [sqToBase_coe, sqOfBase_coe, IsPullback.lift_fst, Category.assoc, mκ_fst, ha]
    · rw [sqToBase_coe, sqOfBase_coe, IsPullback.lift_snd, Category.assoc, mκ_snd, ← Category.assoc, X.2]
  have hY : sqToBase (sqκ f r q κ hκ) Y = sqOfBase (sqA f r) b := by
    apply Subtype.ext; apply (sqA f r).hom_ext
    · rw [sqToBase_coe, sqOfBase_coe, IsPullback.lift_fst, Category.assoc, mκ_fst, hb]
    · rw [sqToBase_coe, sqOfBase_coe, IsPullback.lift_snd, Category.assoc, mκ_snd, ← Category.assoc, Y.2]
  rw [lawκ, baseChangeSq_mul, sqOfBase_coe, ← mκ_fst f r q κ hκ, ← Category.assoc, IsPullback.lift_fst, hX, hY, locMul,
    sqToBase_coe]

theorem lawκ_inv_coe_fst {W : Scheme.{u}} (u : W ⟶ Spec (CommRingCat.of (Localization.Away q)))
    (X : SchemeHomOver u (pullback.snd f (ιA q)))
    (a : SchemeHomOver ((u ≫ κ) ≫ ιA r) f) (ha : X.1 ≫ pullback.fst f (ιA q) = a.1) :
    ((lawκ f r q κ hκ Lr).inv u X).1 ≫ pullback.fst f (ιA q) = (locInv f r Lr (u ≫ κ) a).1 := by
  have hX : sqToBase (sqκ f r q κ hκ) X = sqOfBase (sqA f r) a := by
    apply Subtype.ext; apply (sqA f r).hom_ext
    · rw [sqToBase_coe, sqOfBase_coe, IsPullback.lift_fst, Category.assoc, mκ_fst, ha]
    · rw [sqToBase_coe, sqOfBase_coe, IsPullback.lift_snd, Category.assoc, mκ_snd, ← Category.assoc, X.2]
  show (sqOfBase (sqκ f r q κ hκ) (Lr.inv _ (sqToBase (sqκ f r q κ hκ) X))).1 ≫ pullback.fst f (ιA q) = _
  rw [sqOfBase_coe, ← mκ_fst f r q κ hκ, ← Category.assoc, IsPullback.lift_fst, hX, locInv, sqToBase_coe]

end Overlap

section Agree

variable {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
  (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
  (r s : R) (Lr : RelativeGroupLaw (Localization.Away r) (pullback.snd f (ιA r)))
  (Ls : RelativeGroupLaw (Localization.Away s) (pullback.snd f (ιA s)))
  (hLr : (Lr.one (𝟙 _)).1 = pullback.lift (ιA r ≫ e.1) (𝟙 _) (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]))
  (hLs : (Ls.one (𝟙 _)).1 = pullback.lift (ιA s ≫ e.1) (𝟙 _) (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]))
  (huniq : ∀ (L L' : RelativeGroupLaw (Localization.Away (r * s)) (pullback.snd f (ιA (r * s)))),
    L.one (𝟙 _) = L'.one (𝟙 _) → L = L')

include hLr hLs huniq

theorem lawκ_fst_eq_lawκ_snd :
    lawκ f r (r * s) (κfst r s) (κfst_ιA r s) Lr = lawκ f s (r * s) (κsnd r s) (κsnd_ιA r s) Ls := by
  apply huniq
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [lawκ_one_coe_fst f e r (r * s) (κfst r s) (κfst_ιA r s) Lr hLr,
      lawκ_one_coe_fst f e s (r * s) (κsnd r s) (κsnd_ιA r s) Ls hLs]
  · rw [((lawκ f r (r * s) (κfst r s) (κfst_ιA r s) Lr).one (𝟙 _)).2,
      ((lawκ f s (r * s) (κsnd r s) (κsnd_ιA r s) Ls).one (𝟙 _)).2]

theorem locMul_fst_eq_locMul_snd {W : Scheme.{u}} (u : W ⟶ Spec (CommRingCat.of (Localization.Away (r * s))))
    (a₁ b₁ : SchemeHomOver ((u ≫ κfst r s) ≫ ιA r) f) (a₂ b₂ : SchemeHomOver ((u ≫ κsnd r s) ≫ ιA s) f)
    (ha : a₁.1 = a₂.1) (hb : b₁.1 = b₂.1) :
    (locMul f r Lr (u ≫ κfst r s) a₁ b₁).1 = (locMul f s Ls (u ≫ κsnd r s) a₂ b₂).1 := by
  have ha' : a₁.1 ≫ f = u ≫ ιA (r * s) := by rw [a₁.2, Category.assoc, κfst_ιA]
  have hb' : b₁.1 ≫ f = u ≫ ιA (r * s) := by rw [b₁.2, Category.assoc, κfst_ιA]
  let X : SchemeHomOver u (pullback.snd f (ιA (r * s))) := ⟨pullback.lift a₁.1 u ha', pullback.lift_snd _ _ _⟩
  let Y : SchemeHomOver u (pullback.snd f (ιA (r * s))) := ⟨pullback.lift b₁.1 u hb', pullback.lift_snd _ _ _⟩
  rw [← lawκ_mul_coe_fst f r (r * s) (κfst r s) (κfst_ιA r s) Lr u X Y a₁ b₁ (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _),
    ← lawκ_mul_coe_fst f s (r * s) (κsnd r s) (κsnd_ιA r s) Ls u X Y a₂ b₂
      ((pullback.lift_fst _ _ _).trans ha) ((pullback.lift_fst _ _ _).trans hb),
    lawκ_fst_eq_lawκ_snd f e r s Lr Ls hLr hLs huniq]

theorem locInv_fst_eq_locInv_snd {W : Scheme.{u}} (u : W ⟶ Spec (CommRingCat.of (Localization.Away (r * s))))
    (a₁ : SchemeHomOver ((u ≫ κfst r s) ≫ ιA r) f) (a₂ : SchemeHomOver ((u ≫ κsnd r s) ≫ ιA s) f) (ha : a₁.1 = a₂.1) :
    (locInv f r Lr (u ≫ κfst r s) a₁).1 = (locInv f s Ls (u ≫ κsnd r s) a₂).1 := by
  have ha' : a₁.1 ≫ f = u ≫ ιA (r * s) := by rw [a₁.2, Category.assoc, κfst_ιA]
  let X : SchemeHomOver u (pullback.snd f (ιA (r * s))) := ⟨pullback.lift a₁.1 u ha', pullback.lift_snd _ _ _⟩
  rw [← lawκ_inv_coe_fst f r (r * s) (κfst r s) (κfst_ιA r s) Lr u X a₁ (pullback.lift_fst _ _ _),
    ← lawκ_inv_coe_fst f s (r * s) (κsnd r s) (κsnd_ιA r s) Ls u X a₂ ((pullback.lift_fst _ _ _).trans ha),
    lawκ_fst_eq_lawκ_snd f e r s Lr Ls hLr hLs huniq]

end Agree

section Global

variable {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
  (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
  (ρ : (Spec (CommRingCat.of R) : Scheme.{u}) → R)
  (hρ : ∀ s : (Spec (CommRingCat.of R) : Scheme.{u}), ρ s ∉ s.asIdeal)
  (L : ∀ s : (Spec (CommRingCat.of R) : Scheme.{u}), RelativeGroupLaw (Localization.Away (ρ s)) (pullback.snd f (ιA (ρ s))))
  (hL : ∀ s : (Spec (CommRingCat.of R) : Scheme.{u}),
    ((L s).one (𝟙 _)).1 = pullback.lift (ιA (ρ s) ≫ e.1) (𝟙 _) (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]))
  (huniq : ∀ (r : R) (L L' : RelativeGroupLaw (Localization.Away r) (pullback.snd f (ιA r))),
    L.one (𝟙 _) = L'.one (𝟙 _) → L = L')

def baseCover : (Spec (CommRingCat.of R)).OpenCover :=
  Scheme.Cover.mkOfCovers (Spec (CommRingCat.of R) : Scheme.{u}) (fun s => Spec (CommRingCat.of (Localization.Away (ρ s))))
    (fun s => ιA (ρ s))
    (fun x => by
      obtain ⟨y, hy⟩ : x ∈ Set.range (ιA (ρ x)).base := by rw [range_ιA]; exact hρ x
      exact ⟨x, y, hy⟩)
    (fun s => inferInstance)

def testCover {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) : T.OpenCover := (baseCover ρ hρ).pullback₁ t

variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

def pt (x : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    SchemeHomOver (pullback.snd t (ιA (ρ s)) ≫ ιA (ρ s)) f :=
  ⟨pullback.fst t (ιA (ρ s)) ≫ x.1, by rw [Category.assoc, x.2]; exact pullback.condition⟩

@[scoped simp] theorem pt_coe (x : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    (pt f ρ t x s).1 = pullback.fst t (ιA (ρ s)) ≫ x.1 := rfl

def gMul (x y : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) : pullback t (ιA (ρ s)) ⟶ A :=
  (locMul f (ρ s) (L s) (pullback.snd t (ιA (ρ s))) (pt f ρ t x s) (pt f ρ t y s)).1

def gInv (x : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) : pullback t (ιA (ρ s)) ⟶ A :=
  (locInv f (ρ s) (L s) (pullback.snd t (ιA (ρ s))) (pt f ρ t x s)).1

theorem gMul_comp (x y : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    gMul f ρ L t x y s ≫ f = pullback.fst t (ιA (ρ s)) ≫ t := by
  rw [gMul, (locMul f (ρ s) (L s) _ _ _).2]; exact pullback.condition.symm

theorem gInv_comp (x : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    gInv f ρ L t x s ≫ f = pullback.fst t (ιA (ρ s)) ≫ t := by
  rw [gInv, (locInv f (ρ s) (L s) _ _).2]; exact pullback.condition.symm

theorem exists_overlapMap (i j : (Spec (CommRingCat.of R) : Scheme.{u})) :
    ∃ u : pullback (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j))) ⟶ Spec (CommRingCat.of (Localization.Away (ρ i * ρ j))),
      u ≫ κfst (ρ i) (ρ j) = pullback.fst (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j))) ≫ pullback.snd t (ιA (ρ i)) ∧
      u ≫ κsnd (ρ i) (ρ j) = pullback.snd (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j))) ≫ pullback.snd t (ιA (ρ j)) := by
  set π₁ := pullback.fst (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j)))
  set π₂ := pullback.snd (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j)))
  have h₁ : π₁ ≫ pullback.fst t (ιA (ρ i)) ≫ t = (π₁ ≫ pullback.snd t (ιA (ρ i))) ≫ ιA (ρ i) := by
    rw [Category.assoc, pullback.condition]
  have h₂ : π₁ ≫ pullback.fst t (ιA (ρ i)) ≫ t = (π₂ ≫ pullback.snd t (ιA (ρ j))) ≫ ιA (ρ j) := by
    rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, Category.assoc]
  have hrange : Set.range (π₁ ≫ pullback.fst t (ιA (ρ i)) ≫ t).base ⊆ Set.range (ιA (ρ i * ρ j)).base := by
    rintro _ ⟨z, rfl⟩
    rw [range_ιA, PrimeSpectrum.basicOpen_mul, TopologicalSpace.Opens.coe_inf]
    refine ⟨?_, ?_⟩
    · rw [← range_ιA, h₁, Scheme.Hom.comp_base, TopCat.comp_app]; exact ⟨_, rfl⟩
    · rw [← range_ιA, h₂, Scheme.Hom.comp_base, TopCat.comp_app]; exact ⟨_, rfl⟩
  refine ⟨IsOpenImmersion.lift (ιA (ρ i * ρ j)) _ hrange, ?_, ?_⟩
  · rw [← cancel_mono (ιA (ρ i)), Category.assoc, κfst_ιA, IsOpenImmersion.lift_fac, h₁]
  · rw [← cancel_mono (ιA (ρ j)), Category.assoc, κsnd_ιA, IsOpenImmersion.lift_fac, h₂]

include e hL huniq

theorem localMul_agree_on_overlap (x y : SchemeHomOver t f) (i j : (Spec (CommRingCat.of R) : Scheme.{u})) :
    pullback.fst (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j))) ≫ gMul f ρ L t x y i =
      pullback.snd (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j))) ≫ gMul f ρ L t x y j := by
  obtain ⟨u, hu₁, hu₂⟩ := exists_overlapMap ρ t i j
  set π₁ := pullback.fst (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j)))
  set π₂ := pullback.snd (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j)))
  have hπ : π₁ ≫ pullback.fst t (ιA (ρ i)) = π₂ ≫ pullback.fst t (ιA (ρ j)) := pullback.condition
  have hx₁ : (π₁ ≫ (pt f ρ t x i).1) ≫ f = (π₁ ≫ pullback.snd t (ιA (ρ i))) ≫ ιA (ρ i) := by
    rw [Category.assoc, (pt f ρ t x i).2, Category.assoc]
  have hy₁ : (π₁ ≫ (pt f ρ t y i).1) ≫ f = (π₁ ≫ pullback.snd t (ιA (ρ i))) ≫ ιA (ρ i) := by
    rw [Category.assoc, (pt f ρ t y i).2, Category.assoc]
  have hx₂ : (π₂ ≫ (pt f ρ t x j).1) ≫ f = (π₂ ≫ pullback.snd t (ιA (ρ j))) ≫ ιA (ρ j) := by
    rw [Category.assoc, (pt f ρ t x j).2, Category.assoc]
  have hy₂ : (π₂ ≫ (pt f ρ t y j).1) ≫ f = (π₂ ≫ pullback.snd t (ιA (ρ j))) ≫ ιA (ρ j) := by
    rw [Category.assoc, (pt f ρ t y j).2, Category.assoc]
  have hx₁' : (π₁ ≫ (pt f ρ t x i).1) ≫ f = (u ≫ κfst (ρ i) (ρ j)) ≫ ιA (ρ i) := by rw [hx₁, hu₁]
  have hy₁' : (π₁ ≫ (pt f ρ t y i).1) ≫ f = (u ≫ κfst (ρ i) (ρ j)) ≫ ιA (ρ i) := by rw [hy₁, hu₁]
  have hx₂' : (π₂ ≫ (pt f ρ t x j).1) ≫ f = (u ≫ κsnd (ρ i) (ρ j)) ≫ ιA (ρ j) := by rw [hx₂, hu₂]
  have hy₂' : (π₂ ≫ (pt f ρ t y j).1) ≫ f = (u ≫ κsnd (ρ i) (ρ j)) ≫ ιA (ρ j) := by rw [hy₂, hu₂]
  rw [gMul, gMul, locMul_comp f (ρ i) (L i) _ π₁ _ _ hx₁ hy₁, locMul_comp f (ρ j) (L j) _ π₂ _ _ hx₂ hy₂,
    locMul_coe_congr f (ρ i) (L i) hu₁.symm (a' := ⟨_, hx₁'⟩) (b' := ⟨_, hy₁'⟩) rfl rfl,
    locMul_coe_congr f (ρ j) (L j) hu₂.symm (a' := ⟨_, hx₂'⟩) (b' := ⟨_, hy₂'⟩) rfl rfl]
  exact locMul_fst_eq_locMul_snd f e (ρ i) (ρ j) (L i) (L j) (hL i) (hL j) (huniq (ρ i * ρ j)) u _ _ _ _
    (by show π₁ ≫ (pt f ρ t x i).1 = π₂ ≫ (pt f ρ t x j).1; rw [pt_coe, pt_coe, ← Category.assoc, hπ, Category.assoc])
    (by show π₁ ≫ (pt f ρ t y i).1 = π₂ ≫ (pt f ρ t y j).1; rw [pt_coe, pt_coe, ← Category.assoc, hπ, Category.assoc])

theorem localInv_agree_on_overlap (x : SchemeHomOver t f) (i j : (Spec (CommRingCat.of R) : Scheme.{u})) :
    pullback.fst (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j))) ≫ gInv f ρ L t x i =
      pullback.snd (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j))) ≫ gInv f ρ L t x j := by
  obtain ⟨u, hu₁, hu₂⟩ := exists_overlapMap ρ t i j
  set π₁ := pullback.fst (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j)))
  set π₂ := pullback.snd (pullback.fst t (ιA (ρ i))) (pullback.fst t (ιA (ρ j)))
  have hπ : π₁ ≫ pullback.fst t (ιA (ρ i)) = π₂ ≫ pullback.fst t (ιA (ρ j)) := pullback.condition
  have hx₁ : (π₁ ≫ (pt f ρ t x i).1) ≫ f = (π₁ ≫ pullback.snd t (ιA (ρ i))) ≫ ιA (ρ i) := by
    rw [Category.assoc, (pt f ρ t x i).2, Category.assoc]
  have hx₂ : (π₂ ≫ (pt f ρ t x j).1) ≫ f = (π₂ ≫ pullback.snd t (ιA (ρ j))) ≫ ιA (ρ j) := by
    rw [Category.assoc, (pt f ρ t x j).2, Category.assoc]
  have hx₁' : (π₁ ≫ (pt f ρ t x i).1) ≫ f = (u ≫ κfst (ρ i) (ρ j)) ≫ ιA (ρ i) := by rw [hx₁, hu₁]
  have hx₂' : (π₂ ≫ (pt f ρ t x j).1) ≫ f = (u ≫ κsnd (ρ i) (ρ j)) ≫ ιA (ρ j) := by rw [hx₂, hu₂]
  rw [gInv, gInv, locInv_comp f (ρ i) (L i) _ π₁ _ hx₁, locInv_comp f (ρ j) (L j) _ π₂ _ hx₂,
    locInv_coe_congr f (ρ i) (L i) hu₁.symm (a' := ⟨_, hx₁'⟩) rfl,
    locInv_coe_congr f (ρ j) (L j) hu₂.symm (a' := ⟨_, hx₂'⟩) rfl]
  exact locInv_fst_eq_locInv_snd f e (ρ i) (ρ j) (L i) (L j) (hL i) (hL j) (huniq (ρ i * ρ j)) u _ _
    (by show π₁ ≫ (pt f ρ t x i).1 = π₂ ≫ (pt f ρ t x j).1; rw [pt_coe, pt_coe, ← Category.assoc, hπ, Category.assoc])

def mulHom (x y : SchemeHomOver t f) : T ⟶ A :=
  Scheme.Cover.glueMorphisms (testCover ρ hρ t) (fun s => gMul f ρ L t x y s) (fun i j => localMul_agree_on_overlap f e ρ L hL huniq t x y i j)

def invHom (x : SchemeHomOver t f) : T ⟶ A :=
  Scheme.Cover.glueMorphisms (testCover ρ hρ t) (fun s => gInv f ρ L t x s) (fun i j => localInv_agree_on_overlap f e ρ L hL huniq t x i j)

theorem ι_mulHom (x y : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    pullback.fst t (ιA (ρ s)) ≫ mulHom f e ρ hρ L hL huniq t x y = gMul f ρ L t x y s :=
  Scheme.Cover.ι_glueMorphisms (testCover ρ hρ t) _ _ s

theorem ι_invHom (x : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    pullback.fst t (ιA (ρ s)) ≫ invHom f e ρ hρ L hL huniq t x = gInv f ρ L t x s :=
  Scheme.Cover.ι_glueMorphisms (testCover ρ hρ t) _ _ s

theorem mulHom_comp (x y : SchemeHomOver t f) : mulHom f e ρ hρ L hL huniq t x y ≫ f = t :=
  Scheme.Cover.hom_ext (testCover ρ hρ t) _ _ fun s => by
    show pullback.fst t (ιA (ρ s)) ≫ _ = pullback.fst t (ιA (ρ s)) ≫ t
    rw [← Category.assoc, ι_mulHom, gMul_comp]

theorem invHom_comp (x : SchemeHomOver t f) : invHom f e ρ hρ L hL huniq t x ≫ f = t :=
  Scheme.Cover.hom_ext (testCover ρ hρ t) _ _ fun s => by
    show pullback.fst t (ιA (ρ s)) ≫ _ = pullback.fst t (ιA (ρ s)) ≫ t
    rw [← Category.assoc, ι_invHom, gInv_comp]

def mulPt (x y : SchemeHomOver t f) : SchemeHomOver t f := ⟨mulHom f e ρ hρ L hL huniq t x y, mulHom_comp f e ρ hρ L hL huniq t x y⟩

def invPt (x : SchemeHomOver t f) : SchemeHomOver t f := ⟨invHom f e ρ hρ L hL huniq t x, invHom_comp f e ρ hρ L hL huniq t x⟩

def onePt : SchemeHomOver t f := ⟨t ≫ e.1, by rw [Category.assoc, e.2, Category.comp_id]⟩

theorem pt_mulPt (x y : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    pt f ρ t (mulPt f e ρ hρ L hL huniq t x y) s = locMul f (ρ s) (L s) (pullback.snd t (ιA (ρ s))) (pt f ρ t x s) (pt f ρ t y s) :=
  Subtype.ext (ι_mulHom f e ρ hρ L hL huniq t x y s)

theorem pt_invPt (x : SchemeHomOver t f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    pt f ρ t (invPt f e ρ hρ L hL huniq t x) s = locInv f (ρ s) (L s) (pullback.snd t (ιA (ρ s))) (pt f ρ t x s) :=
  Subtype.ext (ι_invHom f e ρ hρ L hL huniq t x s)

omit huniq in
theorem pt_onePt (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    pt f ρ t (onePt f e t) s = locOne f (ρ s) (L s) (pullback.snd t (ιA (ρ s))) := by
  apply Subtype.ext
  rw [locOne_coe f (ρ s) (L s) e (hL s), pt_coe]
  show pullback.fst t (ιA (ρ s)) ≫ t ≫ e.1 = _
  rw [← Category.assoc, pullback.condition, Category.assoc]

def constructedGroupLaw : RelativeGroupLaw R f where
  mul t x y := mulPt f e ρ hρ L hL huniq t x y
  one t := onePt f e t
  inv t x := invPt f e ρ hρ L hL huniq t x
  mul_assoc t x y z := by
    apply Subtype.ext
    apply Scheme.Cover.hom_ext (testCover ρ hρ t)
    intro s
    show (pt f ρ t (mulPt f e ρ hρ L hL huniq t (mulPt f e ρ hρ L hL huniq t x y) z) s).1 =
      (pt f ρ t (mulPt f e ρ hρ L hL huniq t x (mulPt f e ρ hρ L hL huniq t y z)) s).1
    rw [pt_mulPt, pt_mulPt, pt_mulPt, pt_mulPt, locMul_assoc]
  one_mul t x := by
    apply Subtype.ext
    apply Scheme.Cover.hom_ext (testCover ρ hρ t)
    intro s
    show (pt f ρ t (mulPt f e ρ hρ L hL huniq t (onePt f e t) x) s).1 = (pt f ρ t x s).1
    rw [pt_mulPt, pt_onePt f e ρ L hL, locOne_mul]
  mul_one t x := by
    apply Subtype.ext
    apply Scheme.Cover.hom_ext (testCover ρ hρ t)
    intro s
    show (pt f ρ t (mulPt f e ρ hρ L hL huniq t x (onePt f e t)) s).1 = (pt f ρ t x s).1
    rw [pt_mulPt, pt_onePt f e ρ L hL, locMul_one]
  inv_mul_cancel t x := by
    apply Subtype.ext
    apply Scheme.Cover.hom_ext (testCover ρ hρ t)
    intro s
    show (pt f ρ t (mulPt f e ρ hρ L hL huniq t (invPt f e ρ hρ L hL huniq t x) x) s).1 = (pt f ρ t (onePt f e t) s).1
    rw [pt_mulPt, pt_invPt, locInv_mul, pt_onePt f e ρ L hL]
  mul_natural t t' ψ hψ x y := by
    apply Subtype.ext
    apply Scheme.Cover.hom_ext (testCover ρ hρ t')
    intro s
    show pullback.fst t' (ιA (ρ s)) ≫ ψ ≫ mulHom f e ρ hρ L hL huniq t x y =
      pullback.fst t' (ιA (ρ s)) ≫ mulHom f e ρ hρ L hL huniq t' _ _

    let θ : pullback t' (ιA (ρ s)) ⟶ pullback t (ιA (ρ s)) :=
      pullback.lift (pullback.fst t' (ιA (ρ s)) ≫ ψ) (pullback.snd t' (ιA (ρ s))) (by rw [Category.assoc, hψ]; exact pullback.condition)
    have hθ₁ : θ ≫ pullback.fst t (ιA (ρ s)) = pullback.fst t' (ιA (ρ s)) ≫ ψ := pullback.lift_fst _ _ _
    have hθ₂ : θ ≫ pullback.snd t (ιA (ρ s)) = pullback.snd t' (ιA (ρ s)) := pullback.lift_snd _ _ _
    have hx : (θ ≫ (pt f ρ t x s).1) ≫ f = (θ ≫ pullback.snd t (ιA (ρ s))) ≫ ιA (ρ s) := by
      rw [Category.assoc, (pt f ρ t x s).2, Category.assoc]
    have hy : (θ ≫ (pt f ρ t y s).1) ≫ f = (θ ≫ pullback.snd t (ιA (ρ s))) ≫ ιA (ρ s) := by
      rw [Category.assoc, (pt f ρ t y s).2, Category.assoc]
    rw [← Category.assoc, ← hθ₁, Category.assoc, ι_mulHom, ι_mulHom, gMul, gMul, locMul_comp f (ρ s) (L s) _ θ _ _ hx hy]
    exact locMul_coe_congr f (ρ s) (L s) hθ₂
      (by show θ ≫ (pt f ρ t x s).1 = (pt f ρ t' _ s).1; rw [pt_coe, pt_coe, ← Category.assoc, hθ₁, Category.assoc]; rfl)
      (by show θ ≫ (pt f ρ t y s).1 = (pt f ρ t' _ s).1; rw [pt_coe, pt_coe, ← Category.assoc, hθ₁, Category.assoc]; rfl)

theorem constructedGroupLaw_one : (constructedGroupLaw f e ρ hρ L hL huniq).one (𝟙 _) = e := Subtype.ext (Category.id_comp _)

end Global

end GlueBody
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_of_forall_exists_away.GlueBody"

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (hloc : ∀ s : Spec (CommRingCat.of R), ∃ (r : R), r ∉ s.asIdeal ∧
      ∃ L : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))),
        (L.one (𝟙 _)).1 = pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]))
    (huniq : ∀ (r : R) (L L' : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))),
        L.one (𝟙 _) = L'.one (𝟙 _) → L = L') :
    ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = e := by
  choose ρ hρ L hL using hloc
  exact ⟨GlueBody.constructedGroupLaw f e ρ hρ L hL huniq, GlueBody.constructedGroupLaw_one f e ρ hρ L hL huniq⟩

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_of_forall_exists_away.GlueBody"
end S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_of_forall_exists_away
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.exists_relativeGroupLaw_one_eq_of_forall_exists_away
    {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (hloc : ∀ s : Spec (CommRingCat.of R), ∃ (r : R), r ∉ s.asIdeal ∧
      ∃ L : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))),
        (L.one (𝟙 _)).1 = pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]))
    (huniq : ∀ (r : R) (L L' : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))),
        L.one (𝟙 _) = L'.one (𝟙 _) → L = L') :
    ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = e := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_of_forall_exists_away.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_away_of_smooth_of_isProper

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f) (hc : ∀ s : Spec (CommRingCat.of R), _root_.IsConnected (f.base ⁻¹' {s}))
    (r : R) (L : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))) :
    AbelianSchemePropertyBundle (Localization.Away r)
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))) := by
  haveI := hs
  haveI := hp
  refine ⟨inferInstance, MorphismProperty.pullback_snd (P := @IsProper) _ _ hp, ?_, ⟨L⟩⟩
  intro s'

  have hinj : Function.Injective
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).base :=
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).isOpenEmbedding.injective
  have key : (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))).base ⁻¹' {s'} =
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))).base ⁻¹'
        (f.base ⁻¹' {(Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).base s'}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have hcond := Scheme.Hom.comp_apply (pullback.fst f _) f z
    rw [pullback.condition, Scheme.Hom.comp_apply] at hcond

    constructor
    · intro hz; rw [← hcond, hz]
    · intro hz; exact hinj (hcond.trans hz)
  rw [key]
  refine (hc _).preimage_of_isOpenMap (pullback.fst f _).isOpenEmbedding.injective
    (pullback.fst f _).isOpenEmbedding.isOpenMap ?_
  rw [Scheme.Pullback.range_fst]
  intro a ha
  exact ⟨s', ha.symm⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_away_of_smooth_of_isProper
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.baseChange_away_of_smooth_of_isProper
    {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f) (hc : ∀ s : Spec (CommRingCat.of R), _root_.IsConnected (f.base ⁻¹' {s}))
    (r : R) (L : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))) :
    AbelianSchemePropertyBundle (Localization.Away r)
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_away_of_smooth_of_isProper.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing
attribute [-instance] instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin
attribute [-instance] AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup
attribute [-instance] TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂
attribute [-instance] ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f) (hc : ∀ s : Spec (CommRingCat.of R), _root_.IsConnected (f.base ⁻¹' {s}))
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      AbelianSchemePropertyBundle k (pullback.snd f s)) :
    ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = e ∧ L.IsCommutative ∧
      ∀ L' : RelativeGroupLaw R f, L'.one (𝟙 _) = e → L' = L := by
  obtain ⟨L, hL⟩ := GoodReductionJacobian.exists_relativeGroupLaw_one_eq_of_forall_exists_away f e
    (fun s => GoodReductionJacobian.exists_away_relativeGroupLaw_baseChange_one_eq_of_isNoetherianRing_of_isClopen
      f hs hp N ι hι hιf e Set.univ isClopen_univ (fun s _ => hc s) (fun k _ _ s _ => exists_place_above₆ k s) s (Set.mem_univ s))
    (fun r L L' h => GoodReductionJacobian.RelativeGroupLaw.eq_of_one_eq_of_abelianSchemePropertyBundle
      (GoodReductionJacobian.AbelianSchemePropertyBundle.baseChange_away_of_smooth_of_isProper f hs hp hc r L) L L' h)
  have hA : AbelianSchemePropertyBundle R f := ⟨hs, hp, hc, ⟨L⟩⟩
  exact ⟨L, hL, GoodReductionJacobian.AbelianSchemePropertyBundle.isCommutative hA L,
    fun L' h' => GoodReductionJacobian.RelativeGroupLaw.eq_of_one_eq_of_abelianSchemePropertyBundle hA L' L (h'.trans hL.symm)⟩
end S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin
attribute [-instance] AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup
attribute [-instance] TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂
attribute [-instance] ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (hs : Smooth f) (hp : IsProper f) (hc : ∀ s : Spec (CommRingCat.of R), _root_.IsConnected (f.base ⁻¹' {s}))
    (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
    (hιf : ι ≫ ProjSpace.π R N = f)
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      AbelianSchemePropertyBundle k (pullback.snd f s)) :
    ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = e ∧ L.IsCommutative ∧
      ∀ L' : RelativeGroupLaw R f, L'.one (𝟙 _) = e → L' = L := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing.solution
end
