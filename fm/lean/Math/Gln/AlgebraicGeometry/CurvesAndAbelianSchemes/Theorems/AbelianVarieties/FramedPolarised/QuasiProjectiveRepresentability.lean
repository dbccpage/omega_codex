import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafOfHomogeneousIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ClosedSubschemeFinitePresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.Saturation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartIdealMembership
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafEqKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChangeUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointOfFlatSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GeneratedInOneDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.HilbertFunctionPolynomialBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegral
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreSmoothBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianPullbackGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianGroupLawDeterminedByIdentity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.Representability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.LocallyClosedLocus
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawExistence.JacobianAbelianFibreLocusOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawExistence.JacobianGroupLawOfAbelianFibres
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.KrullFibreConnectedDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionBasisLocusOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionLocusIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionBasisLocusClopen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianTorsionBasisLocusBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.LineBundleOfMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionBasisPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ClosedSubschemeDeterminedByForms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.SectionBasisPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.SmoothIrreducibleFibresOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChangeComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawExistence.JacobianGroupLawOfSmoothProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Projective.ProductClosedImmersionPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.HilbertPointOfFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.EmptyWithoutHilbertPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.FactorizationIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.NonemptyOverZeroRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.IsoOfSameMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TransportIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.UniqueUpToUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_closedImmersion_flat_lfp_forall_mem_iff_of_point_hilbertFunctionOf
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj
attribute [-simp] PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false
set_option maxHeartbeats 1600000
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HilbertPointClosedSubscheme

def sheafOf (n : ℕ) (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A)) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).IdealSheafData :=
  (AlgebraicGeometry.ProjSpace.exists_idealSheafData_ideal_basicOpen_eq_span n A I).choose

theorem sheafOf_spec (n : ℕ) (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A)) :
    ∀ i : Fin (n + 1),
        (sheafOf n A I).ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) (ProjSpace.X_mem_one A n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          F ∈ I ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) } :=
  (AlgebraicGeometry.ProjSpace.exists_idealSheafData_ideal_basicOpen_eq_span n A I).choose_spec

def Phi (n : ℕ) (h : ℕ → ℕ) (A : Type) [CommRing A] (p : Point A n h) :
    (Z : Scheme.{0}) × (Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) :=
  ⟨(sheafOf n A p.I).subscheme, (sheafOf n A p.I).subschemeι⟩

scoped instance instClosed (n : ℕ) (h : ℕ → ℕ) (A : Type) [CommRing A] (p : Point A n h) :
    IsClosedImmersion (Phi n h A p).2 := by
  dsimp [Phi]; infer_instance

theorem degree_ge_of_mem_span {A : Type} [CommRing A] {n m : ℕ}
    (S : Set (MvPolynomial (Fin (n + 1)) A)) (hS : ∀ s ∈ S, s.IsHomogeneous m)
    (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ Ideal.span S) :
    ∀ c ∈ F.support, m ≤ c.degree := by
  classical
  induction hF using Submodule.span_induction with
  | mem x hx =>
    intro c hc
    have := (hS x hx)  (mem_support_iff.mp hc)

    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [Finsupp.degree]
    exact le_of_eq this.symm
  | zero => intro c hc; simp at hc
  | add x y _ _ hx hy =>
    intro c hc
    rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with h | h
    · exact hx c h
    · exact hy c h
  | smul a x _ hx =>
    intro c hc
    rw [smul_eq_mul] at hc
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a x hc)
    rw [(map_add Finsupp.degree)]
    exact le_add_left (hx c₂ hc₂)

theorem eq_zero_of_mem_span_of_lt {A : Type} [CommRing A] {n m d : ℕ}
    (S : Set (MvPolynomial (Fin (n + 1)) A)) (hS : ∀ s ∈ S, s.IsHomogeneous m)
    (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ Ideal.span S) (hFd : F.IsHomogeneous d) (hd : d < m) :
    F = 0 := by
  classical
  by_contra hne
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
  have h1 := degree_ge_of_mem_span S hS F hF c hc
  have h2 : c.degree = d := by
    have := hFd (mem_support_iff.mp hc)
    simpa [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum] using this
  omega

theorem le_of_forall_isHomogeneous {A : Type} [CommRing A] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I)
    (h : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A), F.IsHomogeneous d → F ∈ I → F ∈ J) :
    I ≤ J := by
  intro f hf
  rw [← sum_homogeneousComponent f]
  exact Ideal.sum_mem _ fun d _ => h d _ (homogeneousComponent_isHomogeneous d f) (hI f hf d)

end HilbertPointClosedSubscheme
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_closedImmersion_flat_lfp_forall_mem_iff_of_point_hilbertFunctionOf.HilbertPointClosedSubscheme"

open HilbertPointClosedSubscheme in
theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      ∃ Φ : ∀ (A : Type) [CommRing A], Point A n (hilbertFunctionOf n P m) →
          (Z : Scheme.{0}) × (Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)),

        (∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m)),
          IsClosedImmersion (Φ A p).2 ∧ Flat ((Φ A p).2 ≫ ProjSpace.π A n) ∧
            LocallyOfFinitePresentation ((Φ A p).2 ≫ ProjSpace.π A n)) ∧

        (∀ (A : Type) [CommRing A] (p q : Point A n (hilbertFunctionOf n P m)),
          (∃ e : (Φ A p).1 ≅ (Φ A q).1, e.hom ≫ (Φ A q).2 = (Φ A p).2) → p = q) ∧

        (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
            (p : Point A n (hilbertFunctionOf n P m)) (q : Point B n (hilbertFunctionOf n P m)),
          q.I = Ideal.map (MvPolynomial.map (algebraMap A B)) p.I →
          ∃ e : (Φ B q).1 ⟶ (Φ A p).1,
            IsPullback e ((Φ B q).2 ≫ ProjSpace.π B n) ((Φ A p).2 ≫ ProjSpace.π A n)
              (Spec.map (CommRingCat.ofHom (algebraMap A B))) ∧
            e ≫ (Φ A p).2 = (Φ B q).2 ≫ ProjSpace.map A B n) ∧

        (∀ (A : Type) [CommRing A] (Z : Scheme.{0}) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)),
          IsClosedImmersion ι → Flat (ι ≫ ProjSpace.π A n) → LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n) →
          (∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra A k],
            ∃ (q : Point k n (hilbertFunctionOf n P m)) (e : (Φ k q).1 ⟶ Z),
              IsPullback e ((Φ k q).2 ≫ ProjSpace.π k n) (ι ≫ ProjSpace.π A n)
                (Spec.map (CommRingCat.ofHom (algebraMap A k))) ∧
              e ≫ ι = (Φ k q).2 ≫ ProjSpace.map A k n) →
          ∃ (p : Point A n (hilbertFunctionOf n P m)) (e : (Φ A p).1 ≅ Z), e.hom ≫ ι = (Φ A p).2) ∧

        (∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m)) (d : ℕ), m ≤ d →
          ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
            (F ∈ p.I ↔ ∀ i : Fin (n + 1),
              ((Φ A p).2.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i)))
                ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })) = 0)) := by
  classical

  obtain ⟨D₃, hD₃⟩ := AlgebraicGeometry.HilbertFunctor.exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf n P hP
  obtain ⟨D₄, hD₄⟩ := AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_span_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation n P hP
  obtain ⟨Dg, hDg⟩ := MvPolynomial.exists_forall_finrank_piece_succ_le_eval_and_exists_eq_eval n P hP
  obtain ⟨K₀, _, I₀, hI₀, d₁, hd₁⟩ := hP
  refine ⟨max (max D₃ D₄) (max Dg d₁), fun m hm => ?_⟩
  have hm₃ : D₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm₄ : D₄ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hmg : Dg ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm₁ : d₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm

  have hcast : ∀ e : ℕ, m ≤ e → ((hilbertFunctionOf n P m e : ℕ) : ℚ) = P.eval (e : ℚ) := by
    intro e he
    have hPe := hd₁ e (le_trans hm₁ he)
    simp only [hilbertFunctionOf, if_neg (not_lt.mpr he)]
    rw [← hPe, Int.floor_natCast, Int.toNat_natCast]

  have hgen : ∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m)),
      p.I = Ideal.span {f | f ∈ p.I ∧ f.IsHomogeneous m} := by
    intro A _ p
    refine AlgebraicGeometry.HilbertFunctor.Point.I_eq_span_of_forall_finrank_piece_succ_le n m (hilbertFunctionOf n P m) ?_ ?_ A p
    · intro d hd; simp [hilbertFunctionOf, hd]
    · intro e he K _ J hJ hJe
      have he1 : m ≤ e + 1 := Nat.le_succ_of_le he
      have h1 := (hDg e (le_trans hmg he)).1 K J hJ (by rw [hJe]; exact hcast e he)
      rw [show ((e : ℚ) + 1) = ((e + 1 : ℕ) : ℚ) by push_cast; ring, ← hcast (e + 1) he1] at h1
      exact_mod_cast h1

  have comp_eq_chart : ∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m))
      (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
      (F ∈ p.I ↔ ∀ i : Fin (n + 1),
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) ∈
          Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          F ∈ p.I ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) := by
    intro A _ p d hd F hF
    constructor
    · intro hFI i
      exact (AlgebraicGeometry.ProjSpace.awayToSection_mk_mem_span_iff_exists_X_pow_mul_mem n A p.I i d F hF).mpr ⟨0, by simpa using hFI⟩
    · intro hall
      exact hD₃ m hm₃ A p d hd F hF fun i => (AlgebraicGeometry.ProjSpace.awayToSection_mk_mem_span_iff_exists_X_pow_mul_mem n A p.I i d F hF).mp (hall i)
  refine ⟨fun A _ p => Phi n _ A p, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro A _ p
    refine ⟨inferInstance, ?_, ?_⟩
    · exact AlgebraicGeometry.HilbertFunctor.Point.flat_comp_of_ideal_basicOpen_eq_span n A _ p (sheafOf n A p.I) (sheafOf_spec n A p.I)
    · refine AlgebraicGeometry.ProjSpace.locallyOfFinitePresentation_comp_of_fg_of_ideal_basicOpen_eq_span n A p.I p.homogeneous ?_ (sheafOf n A p.I) (sheafOf_spec n A p.I)

      set Sm : Submodule A (MvPolynomial (Fin (n + 1)) A) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A m with hSm
      set Km : Submodule A Sm := Submodule.comap Sm.subtype (p.I.restrictScalars A) with hKm

      have hSmfg : Sm.FG := by
        have h1 : (MvPolynomial.restrictTotalDegree (Fin (n + 1)) A m).FG :=
          Submodule.fg_top _ |>.mp Module.Finite.fg_top
        have h2 : Sm = Submodule.map (homogeneousComponent m) (MvPolynomial.restrictTotalDegree (Fin (n + 1)) A m) := by
          apply le_antisymm
          · intro f hf
            refine Submodule.mem_map.mpr ⟨f, ?_, ?_⟩
            · rw [MvPolynomial.mem_restrictTotalDegree]
              exact ((MvPolynomial.mem_homogeneousSubmodule m f).mp (hSm ▸ hf)).totalDegree_le
            · rw [homogeneousComponent_of_mem (hSm ▸ hf), if_pos rfl]
          · rintro f ⟨g, -, rfl⟩
            rw [hSm]; exact homogeneousComponent_mem m g
        rw [h2]; exact h1.map _
      haveI : Module.Finite A Sm := Module.Finite.iff_fg.mpr hSmfg
      haveI : Module.Projective A (Sm ⧸ Km) := by rw [hKm, hSm]; exact p.projective_piece m

      have hKmfg : Km.FG := by
        obtain ⟨s, hs⟩ := Module.projective_lifting_property Km.mkQ LinearMap.id (Submodule.mkQ_surjective Km)
        have hKr : Km = LinearMap.range (LinearMap.id - s ∘ₗ Km.mkQ) := by
          apply le_antisymm
          · intro x hx
            refine ⟨x, ?_⟩
            simp [(Submodule.Quotient.mk_eq_zero Km).mpr hx]
          · rintro x ⟨y, rfl⟩
            have := LinearMap.congr_fun hs (Km.mkQ y)
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
              Submodule.mkQ_apply] at this
            refine (Submodule.Quotient.mk_eq_zero Km).mp ?_
            simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply,
              Submodule.mkQ_apply, Submodule.Quotient.mk_sub]
            rw [sub_eq_zero]
            exact this.symm
        rw [hKr, LinearMap.range_eq_map]
        exact Module.Finite.fg_top.map _
      obtain ⟨T, hT⟩ := hKmfg
      refine ⟨(T.image (fun x : ↥Sm => (↑x : MvPolynomial (Fin (n + 1)) A))), ?_⟩
      rw [hgen A p]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro f hf
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
        have hxK : x ∈ Km := hT ▸ Submodule.subset_span hx
        refine Ideal.subset_span ⟨?_, ?_⟩
        · rw [hKm] at hxK; exact hxK
        · exact (MvPolynomial.mem_homogeneousSubmodule m _).mp (hSm ▸ x.2)
      · rw [Ideal.span_le]
        rintro f ⟨hfI, hfm⟩
        have hfS : f ∈ Sm := hSm ▸ (MvPolynomial.mem_homogeneousSubmodule m f).mpr hfm
        have hfK : (⟨f, hfS⟩ : Sm) ∈ Km := by rw [hKm]; exact hfI
        rw [← hT] at hfK

        have : f ∈ Submodule.span A ((fun x : ↥Sm => (↑x : MvPolynomial (Fin (n + 1)) A)) '' (T : Set ↥Sm)) := by
          have := Submodule.apply_mem_span_image_of_mem_span (Sm.subtype) hfK
          simpa using this
        refine (Submodule.span_le_restrictScalars A _ _) (by simpa [Finset.coe_image] using this)
  ·
    intro A _ p q ⟨e, he⟩
    have hker : sheafOf n A p.I = sheafOf n A q.I := by
      have h1 := (sheafOf n A p.I).ker_subschemeι
      have h2 := (sheafOf n A q.I).ker_subschemeι
      change (Phi n _ A p).2.ker = _ at h1
      change (Phi n _ A q).2.ker = _ at h2
      rw [← h1, ← h2, ← he, Scheme.Hom.ker_comp_of_isIso]
    have key : ∀ (p q : Point A n (hilbertFunctionOf n P m)), sheafOf n A p.I = sheafOf n A q.I →
        ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A), F.IsHomogeneous d → F ∈ p.I → F ∈ q.I := by
      intro p q hpq d F hF hFp
      rcases lt_or_ge d m with hd | hd
      · have : F = 0 := by
          refine eq_zero_of_mem_span_of_lt {f | f ∈ p.I ∧ f.IsHomogeneous m} (fun s hs => hs.2) F ?_ hF hd
          rw [← hgen A p]; exact hFp
        rw [this]; exact Submodule.zero_mem _
      · rw [comp_eq_chart A q d hd F hF]
        intro i
        rw [← sheafOf_spec n A q.I i, ← hpq, sheafOf_spec n A p.I i]
        exact ((comp_eq_chart A p d hd F hF).mp hFp) i
    apply Point.ext
    exact le_antisymm (le_of_forall_isHomogeneous p.I q.I p.homogeneous (key p q hker))
      (le_of_forall_isHomogeneous q.I p.I q.homogeneous (key q p hker.symm))
  ·
    intro A B _ _ _ p q hq
    have hc : sheafOf n B q.I = (sheafOf n A p.I).comap (ProjSpace.map A B n) := by
      refine AlgebraicGeometry.ProjSpace.eq_comap_map_of_ideal_basicOpen_eq_span n A B p.I p.homogeneous (sheafOf n A p.I) (sheafOf_spec n A p.I) (sheafOf n B q.I) ?_
      rw [← hq]; exact sheafOf_spec n B q.I
    have hPB := AlgebraicGeometry.ProjSpace.isPullback_map A B n
    have H : (Phi n _ A p).2.ker ≤ ((Phi n _ B q).2 ≫ ProjSpace.map A B n).ker := by
      rw [← Scheme.IdealSheafData.map_ker]
      dsimp [Phi]
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, hc]
      exact Scheme.IdealSheafData.le_map_comap _ _
    let e : (Phi n _ B q).1 ⟶ (Phi n _ A p).1 :=
      IsClosedImmersion.lift (Phi n _ A p).2 ((Phi n _ B q).2 ≫ ProjSpace.map A B n) H
    have he : e ≫ (Phi n _ A p).2 = (Phi n _ B q).2 ≫ ProjSpace.map A B n :=
      IsClosedImmersion.lift_fac _ _ _
    refine ⟨e, ?_, he⟩
    have sq := AlgebraicGeometry.isPullback_of_isClosedImmersion (Phi n _ B q).2 (Phi n _ A p).2 e
      (ProjSpace.map A B n) he.symm (by
        dsimp [Phi]
        rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, hc])
    exact sq.flip.paste_vert hPB
  ·
    intro A _ Z ι hι hfl hfp exists_place_above₆
    obtain ⟨p, hp⟩ := hD₄ m hm₄ A Z ι hι hfl hfp (by
      intro k _ _ _ Zk ιk e hιk hsq hcomm
      obtain ⟨q, e₀, hsq₀, hcomm₀⟩ := exists_place_above₆ k
      obtain ⟨φ, hφ₁, hφ₂⟩ := AlgebraicGeometry.ProjSpace.exists_iso_hom_comp_eq_of_isPullback_of_comp_eq_map n A k Z ι (Phi n _ k q).1 (Phi n _ k q).2 e₀ hsq₀ hcomm₀ Zk ιk e hsq hcomm
      refine ⟨q, fun d hd F hF => ?_⟩
      rw [comp_eq_chart k q d hd F hF]
      refine forall_congr' fun i => ?_
      rw [← sheafOf_spec n k q.I i]
      have hk : (sheafOf n k q.I).ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
          RingHom.ker ((sheafOf n k q.I).subschemeι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))).hom := by
        have := Scheme.Hom.ker_apply (sheafOf n k q.I).subschemeι
          ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i),
            Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i) (ProjSpace.X_mem_one k n i) one_pos⟩
        rw [Scheme.IdealSheafData.ker_subschemeι] at this
        exact this
      have hφ₁' : φ.hom ≫ ιk = (sheafOf n k q.I).subschemeι := hφ₁
      rw [hk, RingHom.mem_ker, ← hφ₁', Scheme.Hom.comp_app]
      change (ConcreteCategory.hom (ιk.app _ ≫ φ.hom.app _)) _ = 0 ↔ _
      rw [CategoryTheory.comp_apply]
      constructor
      · intro h0
        have hinj := (ConcreteCategory.bijective_of_isIso
          (φ.hom.app (ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i)))).1
        apply hinj
        rw [h0, map_zero]
      · intro h0
        rw [h0, map_zero])
    haveI : IsClosedImmersion ι := hι
    have h𝓘 := sheafOf_spec n A p.I
    have hK5 : sheafOf n A p.I = ι.ker := by
      refine AlgebraicGeometry.ProjSpace.eq_ker_of_ideal_basicOpen_eq_span_of_isClosedImmersion n A Z ι hι m (sheafOf n A p.I) ?_
      intro i
      rw [h𝓘 i, hp]
    have hle : ι.ker ≤ (Phi n _ A p).2.ker := by
      dsimp [Phi]; rw [Scheme.IdealSheafData.ker_subschemeι, hK5]
    haveI : IsIso (IsClosedImmersion.lift ι (Phi n _ A p).2 hle) :=
      IsClosedImmersion.isIso_lift ι (Phi n _ A p).2 (by dsimp [Phi]; rw [Scheme.IdealSheafData.ker_subschemeι, hK5])
    exact ⟨p, asIso (IsClosedImmersion.lift ι (Phi n _ A p).2 hle), IsClosedImmersion.lift_fac _ _ _⟩
  ·
    intro A _ p d hd F hF
    rw [comp_eq_chart A p d hd F hF]
    refine forall_congr' fun i => ?_
    rw [← sheafOf_spec n A p.I i]
    have hk : (sheafOf n A p.I).ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
        Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) (ProjSpace.X_mem_one A n i) one_pos⟩ =
        RingHom.ker ((sheafOf n A p.I).subschemeι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))).hom := by
      have := Scheme.Hom.ker_apply (sheafOf n A p.I).subschemeι
        ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) (ProjSpace.X_mem_one A n i) one_pos⟩
      rw [Scheme.IdealSheafData.ker_subschemeι] at this
      exact this
    rw [hk, RingHom.mem_ker]
    rfl
end
end S_AlgebraicGeometry_HilbertFunctor_exists_closedImmersion_flat_lfp_forall_mem_iff_of_point_hilbertFunctionOf
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj
attribute [-simp] PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_closedImmersion_flat_lfp_forall_mem_iff_of_point_hilbertFunctionOf
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      ∃ Φ : ∀ (A : Type) [CommRing A], Point A n (hilbertFunctionOf n P m) →
          (Z : Scheme.{0}) × (Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)),

        (∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m)),
          IsClosedImmersion (Φ A p).2 ∧ Flat ((Φ A p).2 ≫ ProjSpace.π A n) ∧
            LocallyOfFinitePresentation ((Φ A p).2 ≫ ProjSpace.π A n)) ∧

        (∀ (A : Type) [CommRing A] (p q : Point A n (hilbertFunctionOf n P m)),
          (∃ e : (Φ A p).1 ≅ (Φ A q).1, e.hom ≫ (Φ A q).2 = (Φ A p).2) → p = q) ∧

        (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
            (p : Point A n (hilbertFunctionOf n P m)) (q : Point B n (hilbertFunctionOf n P m)),
          q.I = Ideal.map (MvPolynomial.map (algebraMap A B)) p.I →
          ∃ e : (Φ B q).1 ⟶ (Φ A p).1,
            IsPullback e ((Φ B q).2 ≫ ProjSpace.π B n) ((Φ A p).2 ≫ ProjSpace.π A n)
              (Spec.map (CommRingCat.ofHom (algebraMap A B))) ∧
            e ≫ (Φ A p).2 = (Φ B q).2 ≫ ProjSpace.map A B n) ∧

        (∀ (A : Type) [CommRing A] (Z : Scheme.{0}) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)),
          IsClosedImmersion ι → Flat (ι ≫ ProjSpace.π A n) → LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n) →
          (∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra A k],
            ∃ (q : Point k n (hilbertFunctionOf n P m)) (e : (Φ k q).1 ⟶ Z),
              IsPullback e ((Φ k q).2 ≫ ProjSpace.π k n) (ι ≫ ProjSpace.π A n)
                (Spec.map (CommRingCat.ofHom (algebraMap A k))) ∧
              e ≫ ι = (Φ k q).2 ≫ ProjSpace.map A k n) →
          ∃ (p : Point A n (hilbertFunctionOf n P m)) (e : (Φ A p).1 ≅ Z), e.hom ≫ ι = (Φ A p).2) ∧

        (∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m)) (d : ℕ), m ≤ d →
          ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
            (F ∈ p.I ↔ ∀ i : Fin (n + 1),
              ((Φ A p).2.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i)))
                ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })) = 0)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_closedImmersion_flat_lfp_forall_mem_iff_of_point_hilbertFunctionOf.solution
end
section

namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_and_isPreirreducible_fibre_of_isDomain
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f) :
    (Smooth f ∧ QuasiCompact f ∧ IsIntegral A ∧
      ∀ s : ↥(Spec (CommRingCat.of R)), IsPreirreducible (f.base ⁻¹' {s} : Set ↥A)) ∧
    (Smooth (pullback.fst f f ≫ f) ∧ QuasiCompact (pullback.fst f f ≫ f) ∧ IsIntegral (pullback f f) ∧
      ∀ s : ↥(Spec (CommRingCat.of R)), IsPreirreducible ((pullback.fst f f ≫ f).base ⁻¹' {s} : Set ↥(pullback f f))) := by
  haveI : Smooth f := hA.smooth
  haveI : IsProper f := hA.proper
  haveI : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  haveI : IsIntegral A := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian f
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsIntegral (pullback f f) := inferInstance
  have hirrA : ∀ s : ↥(Spec (CommRingCat.of R)), IsIrreducible (f.base ⁻¹' {s} : Set ↥A) :=
    fun s => f.isIrreducible_preimage f.isOpenMap isIrreducible_singleton
  have hirr : ∀ s : ↥(Spec (CommRingCat.of R)),
      IsPreirreducible ((pullback.fst f f ≫ f).base ⁻¹' {s} : Set ↥(pullback f f)) := by
    intro s
    have h := (pullback.fst f f).isIrreducible_preimage (pullback.fst f f).isOpenMap (hirrA s)
    exact h.isPreirreducible
  exact ⟨⟨inferInstance, inferInstance, inferInstance, fun s => (hirrA s).isPreirreducible⟩,
    ⟨inferInstance, inferInstance, inferInstance, hirr⟩⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_and_isPreirreducible_fibre_of_isDomain
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.isIntegral_and_isPreirreducible_fibre_of_isDomain
    {R : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f) :
    (Smooth f ∧ QuasiCompact f ∧ IsIntegral A ∧
      ∀ s : ↥(Spec (CommRingCat.of R)), IsPreirreducible (f.base ⁻¹' {s} : Set ↥A)) ∧
    (Smooth (pullback.fst f f ≫ f) ∧ QuasiCompact (pullback.fst f f ≫ f) ∧ IsIntegral (pullback f f) ∧
      ∀ s : ↥(Spec (CommRingCat.of R)), IsPreirreducible ((pullback.fst f f ≫ f).base ⁻¹' {s} : Set ↥(pullback f f))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_and_isPreirreducible_fibre_of_isDomain.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_smooth_irreducibleSpace_geometricFibre_of_topologicalKrullDim_eq
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of R)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k)
    (hx : RingHom.ker x = s.asIdeal) :
    Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
    topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
    Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x)))) := by

  have hpb : IsPullback (pullback.fst f (Spec.map (CommRingCat.ofHom x))) (pullback.snd f (Spec.map (CommRingCat.ofHom x)))
      f (Spec.map (CommRingCat.ofHom x)) := IsPullback.of_hasPullback _ _
  have hA' : AbelianSchemePropertyBundle k (pullback.snd f (Spec.map (CommRingCat.ofHom x))) :=
    hA.of_isPullback hpb
  obtain ⟨L'⟩ := hA'.hasGroupLaw
  have hint : IsIntegral (pullback f (Spec.map (CommRingCat.ofHom x))) :=
    (GoodReductionJacobian.AbelianSchemePropertyBundle.isIntegral_and_isPreirreducible_fibre_of_isDomain L' hA').1.2.2.1
  refine ⟨hA'.smooth, inferInstance, ?_, ⟨L'⟩⟩

  haveI : Smooth f := hA.smooth
  let s' : ↥(Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
  have h := AlgebraicGeometry.topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected x f
    hA.connectedFibres g hdim s'
  have huniv : (pullback.snd f (Spec.map (CommRingCat.ofHom x))).base ⁻¹' {s'} = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    show (pullback.snd f (Spec.map (CommRingCat.ofHom x))).base a ∈ ({s'} : Set _)
    rw [Set.mem_singleton_iff]
    exact Subsingleton.elim (α := PrimeSpectrum k) _ _
  rw [← h]
  exact (IsHomeomorph.topologicalKrullDim_eq _
    ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)).isHomeomorph).symm
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_smooth_irreducibleSpace_geometricFibre_of_topologicalKrullDim_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.PolarisedAbelianScheme.mk.injEq AlgebraicGeometry.PolarisedAbelianScheme.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian open AlgebraicGeometry hiding topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.smooth_irreducibleSpace_geometricFibre_of_topologicalKrullDim_eq
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of R)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k)
    (hx : RingHom.ker x = s.asIdeal) :
    Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
    topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
    Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x)))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_smooth_irreducibleSpace_geometricFibre_of_topologicalKrullDim_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isSectionBasis_of_isSectionBasisOn_pullback_id

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {S : Type} [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (M : X.Modules) {m : ℕ}
    (σ : Fin m → Γ(M, ⊤))
    (h : Scheme.Modules.IsSectionBasisOn f ((Scheme.Modules.pullback (𝟙 X)).obj M) ((𝟙 X) ⁻¹ᵁ ⊤)
      (fun i => Scheme.Modules.pullbackLocalSection (𝟙 X) (σ i))) :
    Scheme.Modules.IsSectionBasis f M σ := by
  classical

  set e : (Scheme.Modules.pullback (𝟙 X)).obj M ⟶ M := (Scheme.Modules.pullbackId X).hom.app M with he
  haveI : IsIso e := by rw [he]; show IsIso ((Scheme.Modules.pullbackId X).app M).hom; infer_instance
  have hcomp : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫
      (Scheme.Modules.pushforward (𝟙 X)).map e = (Scheme.Modules.pushforwardId X).inv.app M := by
    have h0 := Scheme.Modules.conjugateEquiv_pullbackId_hom X
    have := congrArg (fun (t : 𝟭 _ ⟶ _) => t.app M) h0
    simpa [CategoryTheory.conjugateEquiv_apply_app] using this
  have key : ∀ s : Γ(M, ⊤), (Scheme.Modules.Hom.app e ⊤).hom (Scheme.Modules.pullbackLocalSection (𝟙 X) s) = s := by
    intro s
    have h1 := congrArg (fun t => (Scheme.Modules.Hom.app t ⊤).hom s) hcomp
    exact h1

  have hbij : Function.Bijective (Scheme.Modules.Hom.app e ⊤).hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app e ⊤)
  have hfun : (fun c : Fin m → S =>
      ∑ i, ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) • σ i) =
      (Scheme.Modules.Hom.app e ⊤).hom ∘ (fun c : Fin m → S =>
        ∑ i, ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) •
          (show Γ((Scheme.Modules.pullback (𝟙 X)).obj M, ⊤) from Scheme.Modules.pullbackLocalSection (𝟙 X) (σ i))) := by
    funext c
    simp only [Function.comp_apply, map_sum, Scheme.Modules.Hom.app_smul, key]
  show Function.Bijective _
  rw [hfun]
  exact hbij.comp h
end S_AlgebraicGeometry_Scheme_Modules_isSectionBasis_of_isSectionBasisOn_pullback_id
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.isSectionBasis_of_isSectionBasisOn_pullback_id
    {S : Type} [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (M : X.Modules) {m : ℕ}
    (σ : Fin m → Γ(M, ⊤))
    (h : Scheme.Modules.IsSectionBasisOn f ((Scheme.Modules.pullback (𝟙 X)).obj M) ((𝟙 X) ⁻¹ᵁ ⊤)
      (fun i => Scheme.Modules.pullbackLocalSection (𝟙 X) (σ i))) :
    Scheme.Modules.IsSectionBasis f M σ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isSectionBasis_of_isSectionBasisOn_pullback_id.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_mul_comp_eq_mul_of_isPullback_of_one_comp_eq
attribute [-instance] instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin
attribute [-instance] AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R')}
    (gA : A' ⟶ A) (hgA : IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)))
    (L : RelativeGroupLaw R f) (L' : RelativeGroupLaw R' f') (hA' : AbelianSchemePropertyBundle R' f')
    (hone : (L'.one (𝟙 (Spec (CommRingCat.of R')))).1 ≫ gA =
      Spec.map (CommRingCat.ofHom φ) ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1)
    {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' f') :
    (L'.mul t' x y).1 ≫ gA =
      (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
        ⟨x.1 ≫ gA, by rw [Category.assoc, hgA.w, ← Category.assoc, x.2]⟩
        ⟨y.1 ≫ gA, by rw [Category.assoc, hgA.w, ← Category.assoc, y.2]⟩).1 := by
  letI : Algebra R R' := φ.toAlgebra
  have hgA' : IsPullback gA f' f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := hgA
  obtain ⟨L₁, hmul, hone₁, -⟩ := GoodReductionJacobian.RelativeGroupLaw.exists_forall_mul_comp_eq_of_isPullback f f' gA hgA' L

  have hunit : L₁.one (𝟙 (Spec (CommRingCat.of R'))) = L'.one (𝟙 (Spec (CommRingCat.of R'))) := by
    apply Subtype.ext
    apply hgA.hom_ext
    · rw [hone₁, hone]
      have hn := congrArg Subtype.val (L.one_natural (𝟙 (Spec (CommRingCat.of R))) (Spec.map (CommRingCat.ofHom φ))
        (Spec.map (CommRingCat.ofHom φ)) (Category.comp_id _))
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at hn
      rw [hn]
      congr 2
    · rw [(L₁.one _).2, (L'.one _).2]
  have hL : L₁ = L' := GoodReductionJacobian.RelativeGroupLaw.eq_of_one_eq_of_abelianSchemePropertyBundle hA' L₁ L' hunit
  subst hL
  exact hmul t' x y
end S_GoodReductionJacobian_RelativeGroupLaw_mul_comp_eq_mul_of_isPullback_of_one_comp_eq
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin
attribute [-instance] AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd
attribute [-simp] AlgebraicGeometry.schemeFibreEndo_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt
attribute [-simp] AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.RelativeGroupLaw.mul_comp_eq_mul_of_isPullback_of_one_comp_eq
    {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R')}
    (gA : A' ⟶ A) (hgA : IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)))
    (L : RelativeGroupLaw R f) (L' : RelativeGroupLaw R' f') (hA' : AbelianSchemePropertyBundle R' f')
    (hone : (L'.one (𝟙 (Spec (CommRingCat.of R')))).1 ≫ gA =
      Spec.map (CommRingCat.ofHom φ) ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1)
    {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' f') :
    (L'.mul t' x y).1 ≫ gA =
      (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
        ⟨x.1 ≫ gA, by rw [Category.assoc, hgA.w, ← Category.assoc, x.2]⟩
        ⟨y.1 ≫ gA, by rw [Category.assoc, hgA.w, ← Category.assoc, y.2]⟩).1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_mul_comp_eq_mul_of_isPullback_of_one_comp_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
attribute [-instance] AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module
attribute [-instance] AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy
attribute [-instance] WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers
attribute [-instance] IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instAddCommGroup GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instDistribMulAction GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instInhabited GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId TateModule.instModule TateModule.instSMul GaloisRepAdic.instAddCommGroup GaloisRepAdic.instFree GaloisRepAdic.instFinite GaloisRepAdic.instModule ResidualGaloisRep.instModule ResidualGaloisRep.instModuleFinite ResidualGaloisRep.instAddCommGroup WeierstrassCurve.Affine.Point.instFinite int_three_isPrime int_bot_isPrime CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF
attribute [-instance] CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite PDivisibleGroup.instHopfAlgebra PDivisibleGroup.instModuleFinite PDivisibleGroup.instCommRing PDivisibleGroup.instIsCocomm PDivisibleGroup.instModuleFree PDivisibleGroup.instModuleFlat MvFormalGroup.instIsCommAddMv CerednikDrinfeld.BruhatTits.instGraphActionGLTree CerednikDrinfeld.BruhatTits.instMulActionGLVertex CerednikDrinfeld.BruhatTits.instGraphActionPGLTree CerednikDrinfeld.BruhatTits.instMulActionPGLVertex CerednikDrinfeld.Mumford.dartAction CerednikDrinfeld.FormalODModule.isComm MvFormalGroup.Hom.instNeg MvFormalGroup.End.instAddCommGroup MvFormalGroup.Hom.instAddCommGroup MvFormalGroup.End.instRing MvFormalGroup.End.instMonoid MvFormalGroup.End.instSemiring MvFormalGroup.End.instAddCommMonoid MvFormalGroup.Hom.instZero MvFormalGroup.Hom.instAdd MvFormalGroup.Hom.instAddCommMonoid
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app
attribute [-simp] PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans
attribute [-simp] AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul
attribute [-simp] AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc
attribute [-simp] AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1
attribute [-simp] AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
attribute [-simp] AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one
attribute [-simp] ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.RiemannForm.ofUnitPt_toUnitPt AlgebraicGeometry.RiemannForm.toUnitPt_coe AlgebraicGeometry.RiemannForm.toUnitPt_ofUnitPt AlgebraicGeometry.RiemannForm.ofUnitPt_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ofPoint_toPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_map_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_symm_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_ofPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_symm_apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.mapPoint_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_smul_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero TateModule.smul_apply TateModule.coe_mulP TateModule.proj_apply TateModule.coe_add TateModule.coe_sub WeierstrassCurve.tateModuleRepOfBasis_V TateModule.coe_zero TateModule.rep_apply WeierstrassCurve.tateModuleRep_V
attribute [-simp] WeierstrassCurve.tateModuleRepOfBasis_ρ_apply GaloisRep.padicIntToRingLevel_apply TateModule.coe_neg WeierstrassCurve.tateModuleRep_ρ_apply GaloisRepAdic.mk.injEq GaloisRepAdic.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.injEq ResidualGaloisRep.mk.sizeOf_spec ResidualGaloisRep.mk.injEq ResidualGaloisRep.Equiv.mk.sizeOf_spec ResidualGaloisRep.Equiv.mk.injEq CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff
attribute [-simp] ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply GoodReductionJacobian.RelativeGroupLaw.eigenInclusion_app GoodReductionJacobian.RelativeGroupLaw.eigenSubpresheaf_obj PDivisibleGroup.counit_transition PDivisibleGroup.Hopf.nsmulAlgHom_one PDivisibleGroup.Hopf.torsionIdeal_zero PDivisibleGroup.Hopf.nsmulAlgHom_zero_apply PDivisibleGroup.Hopf.torsionIdeal_one PDivisibleGroup.Hopf.counit_nsmulAlgHom PDivisibleGroup.mk.sizeOf_spec PDivisibleGroup.mk.injEq PDivisibleGroup.height_eq
attribute [-simp] MvFormalGroup.mk.injEq MvFormalGroup.nthSeries_zero MvFormalGroup.Hom.mk.sizeOf_spec MvFormalGroup.Hom.mk.injEq MvFormalGroup.mk.sizeOf_spec AlgebraicGeometry.Scheme.nilpPoints_map_val LT.LatticeTree.IntegralAut.refl_toField LT.LatticeTree.vecPair_one LT.LatticeTree.IntegralAut.mk.sizeOf_spec LT.LatticeTree.galVec_refl LT.LatticeTree.mulVecPair_zero LT.LatticeTree.galVec_apply LT.LatticeTree.vecPair_zero LT.LatticeTree.IntegralAut.refl_toBase LT.LatticeTree.scalarGL_coe LT.LatticeTree.IntegralAut.mk.injEq LT.LatticeTree.IntegralAut.comp_toBase_apply LT.LatticeTree.IntegralAut.unitMap_coe LT.LatticeTree.latticeGal_refl LT.LatticeTree.gammaZero_coe LT.LatticeTree.Vertex.act_mk LT.LatticeTree.Vertex.galAct_mk LT.LatticeTree.twoAdicTransvection_coe LT.LatticeTree.mulVecPair_one LT.LatticeTree.diagSnd_coe LT.LatticeTree.unitOfNeZero_coe LT.LatticeTree.IntegralAut.comp_toField_apply LT.LatticeTree.mulVecLinR_apply CerednikDrinfeld.BruhatTits.vertPermHom_apply CerednikDrinfeld.BruhatTits.gl_smul_mk CerednikDrinfeld.BruhatTits.projGenLinGroup_mk_smul_vertex CerednikDrinfeld.SpecialFormal.Rigidified.mk.injEq CerednikDrinfeld.FormalODModule.actRingHom_apply CerednikDrinfeld.SpecialFormalODModule.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.Hom.mk.injEq CerednikDrinfeld.FormalODModule.map_id CerednikDrinfeld.SpecialFormal.Series.map_id CerednikDrinfeld.SpecialFormal.Rigidified.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.twist_obj CerednikDrinfeld.SpecialFormalODModule.mk.injEq
attribute [-simp] CerednikDrinfeld.FormalODModule.map_varpi CerednikDrinfeld.FormalODModule.map_act CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.injEq CerednikDrinfeld.FormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.Hom.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.map_F CerednikDrinfeld.SpecialFormal.Rigidified.map_n CerednikDrinfeld.SpecialFormal.Rigidified.map_ρ CerednikDrinfeld.SpecialFormal.IsLawHom.toHom_toPowerSeries CerednikDrinfeld.SpecialFormal.Series.map_ringHom_id CerednikDrinfeld.FormalODModule.actEnd_toPowerSeries CerednikDrinfeld.SpecialFormal.Rigidified.map_X CerednikDrinfeld.FormalODModule.varpiEnd_toPowerSeries CerednikDrinfeld.FormalODModule.mk.sizeOf_spec MvFormalGroup.Hom.toPowerSeries_sub MvFormalGroup.linearPartHom_intCast MvFormalGroup.constantCoeff_negSeries MvFormalGroup.toPowerSeries_invHom MvFormalGroup.linearPartHom_neg MvFormalGroup.End.toPowerSeries_sub MvFormalGroup.End.toPowerSeries_neg MvFormalGroup.constantCoeff_invSeries MvFormalGroup.negApprox_zero MvFormalGroup.Hom.toPowerSeries_neg MvFormalGroup.Hom.toPowerSeries_neg' MvFormalGroup.linearPartHom_apply MvFormalGroup.linearPart_zero MvFormalGroup.linearPart_X MvFormalGroup.End.toPowerSeries_mul MvFormalGroup.Hom.toPowerSeries_add MvFormalGroup.End.toPowerSeries_add MvFormalGroup.End.toPowerSeries_one MvFormalGroup.End.toPowerSeries_zero MvFormalGroup.Hom.toPowerSeries_zero MvFormalGroup.linearPartHom_natCast MvFormalGroup.Hom.toPowerSeries_zero' MvFormalGroup.End.toPowerSeries_natCast GoodReductionJacobian.BareDeformation.mk.sizeOf_spec GoodReductionJacobian.BareDeformation.mk.injEq

set_option autoImplicit false

open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HNSol

theorem ideal_eq_of_forall_le_ker_iff {R : Type} [CommRing R] {I J : Ideal R}
    (h : ∀ (R' : Type) [CommRing R'] (χ : R →+* R'), I ≤ RingHom.ker χ ↔ J ≤ RingHom.ker χ) : I = J := by
  apply le_antisymm
  · have := (h (R ⧸ J) (Ideal.Quotient.mk J)).mpr (by rw [Ideal.mk_ker]); rwa [Ideal.mk_ker] at this
  · have := (h (R ⧸ I) (Ideal.Quotient.mk I)).mp (by rw [Ideal.mk_ker]); rwa [Ideal.mk_ker] at this

theorem set_eq_of_forall_range_comap_subset_iff {R : Type} [CommRing R] (U V : Set (PrimeSpectrum R))
    (h : ∀ (R' : Type) [CommRing R'] (χ : R →+* R'),
      Set.range (PrimeSpectrum.comap χ) ⊆ U ↔ Set.range (PrimeSpectrum.comap χ) ⊆ V) : U = V := by
  ext 𝔭
  have key := h 𝔭.asIdeal.ResidueField (algebraMap R 𝔭.asIdeal.ResidueField)
  rw [PrimeSpectrum.residueField_comap, Set.singleton_subset_iff, Set.singleton_subset_iff] at key
  exact key

structure HilbertEmbeddingData (B : Type) [CommRing B] (N g : ℕ) (hf : ℕ → ℕ) where
  Hilb : Scheme.{0}
  ptH : ∀ (A : Type) [CommRing A], Point A N hf ≃ (Spec (CommRingCat.of A) ⟶ Hilb)
  ptH_nat : ∀ (A A' : Type) [CommRing A] [CommRing A'] (φ : A →+* A') (x : Point A N hf) (y : Point A' N hf),
    y.I = Ideal.map (MvPolynomial.map φ) x.I ↔ ptH A' y = Spec.map (CommRingCat.ofHom φ) ≫ ptH A x
  ptH_map : ∀ (A A' : Type) [CommRing A] [CommRing A'] (φ : A →+* A') (x : Point A N hf),
    ∃ y : Point A' N hf, y.I = Ideal.map (MvPolynomial.map φ) x.I
  Φ : ∀ (A : Type) [CommRing A], Point A N hf → (Z : Scheme.{0}) × (Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
  Φ_closed : ∀ (A : Type) [CommRing A] (p : Point A N hf),
    IsClosedImmersion (Φ A p).2 ∧ Flat ((Φ A p).2 ≫ ProjSpace.π A N) ∧ LocallyOfFinitePresentation ((Φ A p).2 ≫ ProjSpace.π A N)
  Φ_inj : ∀ (A : Type) [CommRing A] (p p' : Point A N hf),
    (∃ e : (Φ A p).1 ≅ (Φ A p').1, e.hom ≫ (Φ A p').2 = (Φ A p).2) → p = p'
  Map_baseChange₃ : ∀ (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] (p : Point A N hf) (p' : Point A' N hf),
    p'.I = Ideal.map (MvPolynomial.map (algebraMap A A')) p.I →
    ∃ e : (Φ A' p').1 ⟶ (Φ A p).1,
      IsPullback e ((Φ A' p').2 ≫ ProjSpace.π A' N) ((Φ A p).2 ≫ ProjSpace.π A N) (Spec.map (CommRingCat.ofHom (algebraMap A A'))) ∧
      e ≫ (Φ A p).2 = (Φ A' p').2 ≫ ProjSpace.map A A' N
  W₀ : Scheme.{0}
  πW : W₀ ⟶ Spec (CommRingCat.of B)
  M : ℕ
  jW : W₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) B)
  embedding_isClosedImmersion : IsClosedImmersion jW
  embedding_comp_proj : jW ≫ ProjSpace.π B M = πW
  prH : W₀ ⟶ Hilb
  prY : Fin (2 * g + 1) → (W₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
  projection_comp_proj : ∀ i, prY i ≫ ProjSpace.π B N = πW
  hW : ∀ (R : Type) [CommRing R] [Algebra B R],
    Function.Bijective
      (fun s : {s : Spec (CommRingCat.of R) ⟶ W₀ // s ≫ πW = Spec.map (CommRingCat.ofHom (algebraMap B R))} =>
        (⟨(s.1 ≫ prH, fun i => s.1 ≫ prY i), fun i => by rw [Category.assoc, projection_comp_proj i, s.2]⟩ :
          {y : (Spec (CommRingCat.of R) ⟶ Hilb) × (Fin (2 * g + 1) → (Spec (CommRingCat.of R) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))) //
            ∀ i, y.2 i ≫ ProjSpace.π B N = Spec.map (CommRingCat.ofHom (algebraMap B R))}))

namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf)

noncomputable def β {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : B →+* R :=
  (Scheme.Spec.preimage (s ≫ C.πW)).unop.hom

theorem specMap_β {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) :
    Spec.map (CommRingCat.ofHom (C.β s)) = s ≫ C.πW := by
  show Spec.map (Scheme.Spec.preimage (s ≫ C.πW)).unop = _
  exact Scheme.Spec.map_preimage (s ≫ C.πW)

noncomputable def q {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : Point R N hf := (C.ptH R).symm (s ≫ C.prH)

noncomputable def Z {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : Scheme.{0} := (C.Φ R (C.q s)).1

noncomputable def ι {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : C.Z s ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) := (C.Φ R (C.q s)).2

noncomputable def f {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : C.Z s ⟶ Spec (CommRingCat.of R) :=
  C.ι s ≫ ProjSpace.π R N

scoped instance {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : IsClosedImmersion (C.ι s) := (C.Φ_closed R (C.q s)).1
scoped instance {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : Flat (C.f s) := (C.Φ_closed R (C.q s)).2.1
scoped instance {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : LocallyOfFinitePresentation (C.f s) := (C.Φ_closed R (C.q s)).2.2

noncomputable def sectionToProj {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) (j : Fin (2 * g + 1)) :
    Spec (CommRingCat.of R) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) :=
  letI : Algebra B R := (C.β s).toAlgebra
  (AlgebraicGeometry.ProjSpace.isPullback_map B R N).lift (s ≫ C.prY j) (𝟙 _)
    (by rw [Category.assoc, C.projection_comp_proj, Category.id_comp]; exact (C.specMap_β s).symm)

theorem sectionToProj_π {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) (j : Fin (2 * g + 1)) :
    C.sectionToProj s j ≫ ProjSpace.π R N = 𝟙 _ := by
  letI : Algebra B R := (C.β s).toAlgebra
  exact (AlgebraicGeometry.ProjSpace.isPullback_map B R N).lift_snd _ _ _

theorem sectionToProj_map {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) (j : Fin (2 * g + 1)) :
    letI : Algebra B R := (C.β s).toAlgebra
    C.sectionToProj s j ≫ ProjSpace.map B R N = s ≫ C.prY j := by
  letI : Algebra B R := (C.β s).toAlgebra
  exact (AlgebraicGeometry.ProjSpace.isPullback_map B R N).lift_fst _ _ _

theorem β_comp {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ C.W₀) :
    C.β (Spec.map (CommRingCat.ofHom ψ) ≫ s) = ψ.comp (C.β s) := by
  have h : Spec.map (CommRingCat.ofHom (C.β (Spec.map (CommRingCat.ofHom ψ) ≫ s))) =
      Spec.map (CommRingCat.ofHom (ψ.comp (C.β s))) := by
    rw [specMap_β, Category.assoc, ← specMap_β, ← Spec.map_comp]; rfl
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

theorem q_comp_I {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ C.W₀) :
    (C.q (Spec.map (CommRingCat.ofHom ψ) ≫ s)).I = Ideal.map (MvPolynomial.map ψ) (C.q s).I := by
  apply (C.ptH_nat R R' ψ (C.q s) (C.q _)).mpr
  simp only [q, Equiv.apply_symm_apply, Category.assoc]

theorem exists_cmp {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ C.W₀) :
    letI : Algebra R R' := ψ.toAlgebra
    ∃ e : C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s) ⟶ C.Z s,
      IsPullback e (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s)) (C.f s) (Spec.map (CommRingCat.ofHom ψ)) ∧
      e ≫ C.ι s = C.ι (Spec.map (CommRingCat.ofHom ψ) ≫ s) ≫ ProjSpace.map R R' N := by
  letI : Algebra R R' := ψ.toAlgebra
  exact C.Map_baseChange₃ R R' (C.q s) (C.q _) (C.q_comp_I ψ s)

theorem map_comp_map (A B' C' : Type) [CommRing A] [CommRing B'] [CommRing C'] [Algebra A B'] [Algebra B' C'] [Algebra A C']
    [IsScalarTower A B' C'] (n : ℕ) :
    ProjSpace.map B' C' n ≫ ProjSpace.map A B' n = ProjSpace.map A C' n := by
  have h := (AlgebraicGeometry.ProjSpace.isPullback_comp_and_comp_eq_map_of_isScalarTower (A := A) B' C' (n := n)
    (𝟙 _) (𝟙 _) (𝟙 _) (ProjSpace.map A B' n) (ProjSpace.map B' C' n)
    (by simpa using AlgebraicGeometry.ProjSpace.isPullback_map A B' n) (by simp)
    (by simpa using AlgebraicGeometry.ProjSpace.isPullback_map B' C' n) (by simp)).2
  simpa using h

theorem sectionToProj_comp {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ C.W₀)
    (j : Fin (2 * g + 1)) :
    letI : Algebra R R' := ψ.toAlgebra
    C.sectionToProj (Spec.map (CommRingCat.ofHom ψ) ≫ s) j ≫ ProjSpace.map R R' N = Spec.map (CommRingCat.ofHom ψ) ≫ C.sectionToProj s j := by
  letI : Algebra R R' := ψ.toAlgebra
  letI iB : Algebra B R := (C.β s).toAlgebra
  letI iB' : Algebra B R' := (C.β (Spec.map (CommRingCat.ofHom ψ) ≫ s)).toAlgebra
  haveI : IsScalarTower B R R' := IsScalarTower.of_algebraMap_eq (fun b => by
    show (C.β (Spec.map (CommRingCat.ofHom ψ) ≫ s)) b = ψ ((C.β s) b)
    rw [β_comp]; rfl)
  apply (AlgebraicGeometry.ProjSpace.isPullback_map B R N).hom_ext
  · rw [Category.assoc, map_comp_map B R R' N, sectionToProj_map]
    simp only [Category.assoc]
    rw [sectionToProj_map]
  · rw [Category.assoc, (AlgebraicGeometry.ProjSpace.isPullback_map R R' N).w, ← Category.assoc, sectionToProj_π, Category.id_comp,
      Category.assoc, sectionToProj_π, Category.comp_id]

noncomputable def SectionLiftIdeal {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) (j : Fin (2 * g + 1)) : Ideal R :=
  Classical.choose (AlgebraicGeometry.exists_ideal_forall_exists_comp_eq_specMap_comp_iff_le_ker_of_isClosedImmersion
    (C.ι s) (C.sectionToProj s j))

theorem exists_lift_iff_sectionLiftIdeal_le_ker {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) (j : Fin (2 * g + 1))
    (R' : Type) [CommRing R'] (ψ : R →+* R') :
    (∃ z : Spec (CommRingCat.of R') ⟶ C.Z s, z ≫ C.ι s = Spec.map (CommRingCat.ofHom ψ) ≫ C.sectionToProj s j) ↔ C.SectionLiftIdeal s j ≤ RingHom.ker ψ :=
  Classical.choose_spec (AlgebraicGeometry.exists_ideal_forall_exists_comp_eq_specMap_comp_iff_le_ker_of_isClosedImmersion
    (C.ι s) (C.sectionToProj s j)) R' ψ

theorem sectionLiftIdeal_eq_bot_iff {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) (j : Fin (2 * g + 1)) :
    C.SectionLiftIdeal s j = ⊥ ↔ ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s j := by
  have hk : RingHom.ker (RingHom.id R) = ⊥ := by ext; simp [RingHom.mem_ker]
  rw [← le_bot_iff, ← hk, ← C.exists_lift_iff_sectionLiftIdeal_le_ker s j R (RingHom.id R)]
  simp only [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

theorem sectionLiftIdeal_comp {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ C.W₀)
    (j : Fin (2 * g + 1)) : C.SectionLiftIdeal (Spec.map (CommRingCat.ofHom ψ) ≫ s) j = (C.SectionLiftIdeal s j).map ψ := by
  letI : Algebra R R' := ψ.toAlgebra
  apply ideal_eq_of_forall_le_ker_iff
  intro R'' _ χ
  have hcomap : (C.SectionLiftIdeal s j).map ψ ≤ RingHom.ker χ ↔ C.SectionLiftIdeal s j ≤ RingHom.ker (χ.comp ψ) := by
    rw [Ideal.map_le_iff_le_comap, ← RingHom.comap_ker]
  rw [hcomap, ← C.exists_lift_iff_sectionLiftIdeal_le_ker _ j R'' χ, ← C.exists_lift_iff_sectionLiftIdeal_le_ker s j R'' (χ.comp ψ)]
  obtain ⟨e, hpb, he⟩ := C.exists_cmp ψ s
  have hy := C.sectionToProj_comp ψ s j
  constructor
  · rintro ⟨z', hz'⟩
    refine ⟨z' ≫ e, ?_⟩
    rw [Category.assoc, he, ← Category.assoc, hz', Category.assoc, hy, ← Category.assoc, ← Spec.map_comp]; rfl
  · rintro ⟨z, hz⟩
    have hcomm : z ≫ C.f s = Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom ψ) := by
      rw [HilbertEmbeddingData.f, ← Category.assoc, hz, Category.assoc, sectionToProj_π, Category.comp_id, ← Spec.map_comp]; rfl
    refine ⟨hpb.lift z (Spec.map (CommRingCat.ofHom χ)) hcomm, ?_⟩
    apply (AlgebraicGeometry.ProjSpace.isPullback_map R R' N).hom_ext
    · rw [Category.assoc, ← he, ← Category.assoc, hpb.lift_fst, hz, Category.assoc, hy, ← Category.assoc, ← Spec.map_comp]; rfl
    · rw [Category.assoc, Category.assoc, sectionToProj_π, Category.comp_id, show C.ι _ ≫ ProjSpace.π R' N = C.f _ from rfl, hpb.lift_snd]

theorem exists_I₁ :
    ∃ I₁ : ∀ (R : Type) [CommRing R], (Spec (CommRingCat.of R) ⟶ C.W₀) → Ideal R,
      (∀ (R R' : Type) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ C.W₀),
        I₁ R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I₁ R s).map ψ) ∧
      (∀ (R : Type) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀),
        I₁ R s = ⊥ ↔ ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s j) := by
  refine ⟨fun R _ s => ⨆ j, C.SectionLiftIdeal s j, fun R R' _ _ ψ s => ?_, fun R _ s => ?_⟩
  · rw [Ideal.map_iSup]
    exact iSup_congr fun j => C.sectionLiftIdeal_comp ψ s j
  · rw [iSup_eq_bot]
    exact forall_congr' fun j => C.sectionLiftIdeal_eq_bot_iff s j

def U₂ {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : Set ↥(Spec (CommRingCat.of R)) :=
  {t | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k), RingHom.ker x = t.asIdeal →
    Smooth (pullback.snd (C.f s) (Spec.map (CommRingCat.ofHom x))) ∧
    IrreducibleSpace ↥(pullback (C.f s) (Spec.map (CommRingCat.ofHom x))) ∧
    topologicalKrullDim ↥(pullback (C.f s) (Spec.map (CommRingCat.ofHom x))) = g ∧
    Nonempty (RelativeGroupLaw k (pullback.snd (C.f s) (Spec.map (CommRingCat.ofHom x))))}

scoped instance isProper_f {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : IsProper (C.f s) := by
  show IsProper (C.ι s ≫ ProjSpace.π R N)
  infer_instance

theorem hproj_f {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) :
    ∃ (N' : ℕ) (ι : C.Z s ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N' = C.f s :=
  ⟨N, C.ι s, inferInstance, rfl⟩

noncomputable def secOf {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀)
    (h₁ : ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s 0) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (C.f s) :=
  ⟨h₁.choose, by rw [f, ← Category.assoc, h₁.choose_spec, sectionToProj_π]⟩

theorem isOpen_U₂ {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀)
    (h₁ : ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s 0) : IsOpen (C.U₂ s) :=
  (GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
    (C.f s) (C.hproj_f s) g (C.secOf s h₁)).1

theorem U₂_comp {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ C.W₀)
    (h₁ : ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s 0) :
    C.U₂ (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (C.U₂ s) := by
  obtain ⟨e, hpb, -⟩ := C.exists_cmp ψ s
  exact (GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
    (C.f s) (C.hproj_f s) g (C.secOf s h₁)).2 R' ψ (C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s))
    (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s)) e hpb

section L3
variable {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀)
  (h₁ : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s j)
  (h₂ : C.U₂ s = Set.univ)

noncomputable def zsec (j : Fin (2 * g + 1)) : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (C.f s) :=
  ⟨Classical.choose (h₁ j), by
    rw [HilbertEmbeddingData.f, ← Category.assoc, Classical.choose_spec (h₁ j), sectionToProj_π]⟩

theorem liftedSection_comp_eq_sectionToProj (j : Fin (2 * g + 1)) : (C.zsec s h₁ j).1 ≫ C.ι s = C.sectionToProj s j := Classical.choose_spec (h₁ j)

include h₂ in
theorem hab : ∀ (t : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
    RingHom.ker x = t.asIdeal →
    Smooth (pullback.snd (C.f s) (Spec.map (CommRingCat.ofHom x))) ∧
    IrreducibleSpace ↥(pullback (C.f s) (Spec.map (CommRingCat.ofHom x))) ∧
    topologicalKrullDim ↥(pullback (C.f s) (Spec.map (CommRingCat.ofHom x))) = g ∧
    Nonempty (RelativeGroupLaw k (pullback.snd (C.f s) (Spec.map (CommRingCat.ofHom x)))) := by
  intro t
  have : t ∈ C.U₂ s := by rw [h₂]; exact Set.mem_univ t
  exact this

noncomputable def law : RelativeGroupLaw R (C.f s) :=
  Classical.choose (GoodReductionJacobian.exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre
    (C.f s) (C.hproj_f s) g (C.zsec s h₁ 0) (C.hab s h₂))

theorem law_spec : (C.law s h₁ h₂).one (𝟙 _) = C.zsec s h₁ 0 ∧ (C.law s h₁ h₂).IsCommutative ∧
    ∀ L' : RelativeGroupLaw R (C.f s), L'.one (𝟙 _) = C.zsec s h₁ 0 → L' = C.law s h₁ h₂ :=
  Classical.choose_spec (GoodReductionJacobian.exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre
    (C.f s) (C.hproj_f s) g (C.zsec s h₁ 0) (C.hab s h₂))

include h₂ in
theorem smooth_f : Smooth (C.f s) := by
  obtain ⟨-, hV⟩ := AlgebraicGeometry.isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat (C.f s) g
  have htop : Smooth (C.f s ∣_ ⊤) := hV ⊤ (fun t _ k _ _ x hx => let h := C.hab s h₂ t k x hx; ⟨h.1, h.2.1, h.2.2.1⟩)
  exact AlgebraicGeometry.IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Smooth) (f := C.f s) (fun _ : Unit => ⊤) (by simp)
    (fun _ => htop)

include h₂ in
theorem isConnected_fibre_and_krullDim_eq (t : ↥(Spec (CommRingCat.of R))) :
    _root_.IsConnected ((C.f s).base ⁻¹' {t}) ∧ topologicalKrullDim ↥((C.f s).base ⁻¹' {t}) = g :=
  AlgebraicGeometry.isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre (C.f s) g
    (fun t k _ _ x hx => let h := C.hab s h₂ t k x hx; ⟨h.1, h.2.1, h.2.2.1⟩) t

include h₁ h₂ in

theorem bundle : AbelianSchemePropertyBundle R (C.f s) :=
  ⟨C.smooth_f s h₂, inferInstance, fun t => (C.isConnected_fibre_and_krullDim_eq s h₂ t).1, ⟨C.law s h₁ h₂⟩⟩

noncomputable def TorsionSectionIdeal (n : ℕ) (i : Fin (2 * g)) : Ideal R :=
  Classical.choose (GoodReductionJacobian.RelativeGroupLaw.exists_ideal_nsmul_eq_one_iff_le_ker
    (C.law s h₁ h₂) (C.bundle s h₁ h₂) n (C.zsec s h₁ ⟨i.1 + 1, by omega⟩))

theorem torsionSectionIdeal_spec (n : ℕ) (i : Fin (2 * g)) (R' : Type) [CommRing R'] (φ : R →+* R') :
    (C.law s h₁ h₂).nsmul (Spec.map (CommRingCat.ofHom φ)) n
        (schemeHomOverComp (Spec.map (CommRingCat.ofHom φ)) (Category.comp_id _) (C.zsec s h₁ ⟨i.1 + 1, by omega⟩)) =
      (C.law s h₁ h₂).one (Spec.map (CommRingCat.ofHom φ)) ↔ C.TorsionSectionIdeal s h₁ h₂ n i ≤ RingHom.ker φ :=
  Classical.choose_spec (GoodReductionJacobian.RelativeGroupLaw.exists_ideal_nsmul_eq_one_iff_le_ker
    (C.law s h₁ h₂) (C.bundle s h₁ h₂) n (C.zsec s h₁ ⟨i.1 + 1, by omega⟩)) R' φ

noncomputable def I₃ (n : ℕ) : Ideal R := ⨆ i, C.TorsionSectionIdeal s h₁ h₂ n i

noncomputable def FamilySection (i : Fin (2 * g)) : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (C.f s) :=
  C.zsec s h₁ ⟨i.1 + 1, by omega⟩

def U₄lev (n : ℕ) : Set ↥(Spec (CommRingCat.of R)) :=
  {t | ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k), RingHom.ker sk = t.asIdeal →
    (∀ c c' : Fin (2 * g) → Fin n,
      (C.law s h₁ h₂).finComb (Spec.map (CommRingCat.ofHom sk))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (C.FamilySection s h₁ i)) (fun i => (c i : ℕ)) =
        (C.law s h₁ h₂).finComb (Spec.map (CommRingCat.ofHom sk))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (C.FamilySection s h₁ i)) (fun i => (c' i : ℕ)) →
      c = c') ∧
    (∀ Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) (C.f s),
      (C.law s h₁ h₂).nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = (C.law s h₁ h₂).one (Spec.map (CommRingCat.ofHom sk)) →
      ∃ c : Fin (2 * g) → Fin n,
        (C.law s h₁ h₂).finComb (Spec.map (CommRingCat.ofHom sk))
          (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (C.FamilySection s h₁ i)) (fun i => (c i : ℕ)) = Q)}

noncomputable def polMod : (C.Z s).Modules :=
  Classical.choose (AlgebraicGeometry.ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial (C.ι s))

noncomputable def polPres : (C.polMod s).ProjPresentation (C.f s) N :=
  Classical.choose (Classical.choose_spec (AlgebraicGeometry.ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial (C.ι s)))

theorem polPres_toProj : (C.polPres s).toProj = C.ι s :=
  (Classical.choose_spec (Classical.choose_spec
    (AlgebraicGeometry.ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial (C.ι s)))).1

theorem polMod_isInvertible : Scheme.Modules.IsInvertible (C.polMod s) :=
  ⟨(Classical.choose_spec (Classical.choose_spec
    (AlgebraicGeometry.ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial (C.ι s)))).2⟩

theorem polMod_closedImmersionBySections : Scheme.Modules.ClosedImmersionBySections (C.polMod s) (C.f s) :=
  ⟨N, C.polPres s, by rw [polPres_toProj]; infer_instance⟩

noncomputable def U₄lin : Set ↥(Spec (CommRingCat.of R)) :=
  Classical.choose (GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isOpen_forall_isSectionBasisOn_pullback_iff
    (C.law s h₁ h₂) (C.bundle s h₁ h₂) (C.polMod s) (C.polMod_isInvertible s) (C.polMod_closedImmersionBySections s)
    (C.polPres s).σ)

theorem U₄lin_spec : IsOpen (C.U₄lin s h₁ h₂) ∧
    ∀ (S' : Type) [CommRing S'] (φ : R →+* S')
      (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ C.Z s),
      IsPullback gA f' (C.f s) (Spec.map (CommRingCat.ofHom φ)) →
      (Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj (C.polMod s)) (gA ⁻¹ᵁ ⊤)
          (fun i => Scheme.Modules.pullbackLocalSection gA ((C.polPres s).σ i)) ↔
        Set.range (PrimeSpectrum.comap φ) ⊆ C.U₄lin s h₁ h₂) :=
  Classical.choose_spec (GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isOpen_forall_isSectionBasisOn_pullback_iff
    (C.law s h₁ h₂) (C.bundle s h₁ h₂) (C.polMod s) (C.polMod_isInvertible s) (C.polMod_closedImmersionBySections s)
    (C.polPres s).σ)

noncomputable def U₄ (n : ℕ) : Set ↥(Spec (CommRingCat.of R)) := C.U₄lev s h₁ h₂ n ∩ C.U₄lin s h₁ h₂

end L3

section HomTransport

variable {R R' : Type} [CommRing R] [CommRing R'] {A A' : Scheme.{0}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R')}
  (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)) (gA : A' ⟶ A) (w : gA ≫ f = f' ≫ ι)
  (L : RelativeGroupLaw R f) (L' : RelativeGroupLaw R' f')

def pushAlong {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of R')} (P : SchemeHomOver t' f') : SchemeHomOver (t' ≫ ι) f :=
  ⟨P.1 ≫ gA, by rw [Category.assoc, w, ← Category.assoc, P.2]⟩

@[scoped simp] theorem pushAlong_coe {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of R')} (P : SchemeHomOver t' f') :
    (pushAlong ι gA w P).1 = P.1 ≫ gA := rfl

variable (hmul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' f'),
    (L'.mul t' x y).1 ≫ gA = (L.mul (t' ≫ ι) (pushAlong ι gA w x) (pushAlong ι gA w y)).1)

include hmul in
theorem one_comp_of_mul_comp {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) :
    (L'.one t').1 ≫ gA = (L.one (t' ≫ ι)).1 := by
  letI := L.pointGroup (t' ≫ ι)
  letI := L'.pointGroup t'
  have hΦ : ∀ x y : SchemeHomOver t' f', pushAlong ι gA w (x * y) = pushAlong ι gA w x * pushAlong ι gA w y :=
    fun x y => Subtype.ext (hmul t' x y)
  have h1 : pushAlong ι gA w (1 : SchemeHomOver t' f') = 1 := by
    have h := hΦ 1 1
    rw [mul_one] at h
    exact left_eq_mul.mp h
  exact congrArg Subtype.val h1

include hmul in
theorem nsmul_comp_of_mul_comp {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) (n : ℕ) (P : SchemeHomOver t' f') :
    (L'.nsmul t' n P).1 ≫ gA = (L.nsmul (t' ≫ ι) n (pushAlong ι gA w P)).1 := by
  induction n with
  | zero => simp only [RelativeGroupLaw.nsmul_zero]; exact one_comp_of_mul_comp ι gA w L L' hmul t'
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ, hmul]
    have : pushAlong ι gA w (L'.nsmul t' n P) = L.nsmul (t' ≫ ι) n (pushAlong ι gA w P) := Subtype.ext ih
    rw [this]

end HomTransport

theorem nsmul_coe_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂) (n : ℕ)
    (P₁ : SchemeHomOver t₁ f) (P₂ : SchemeHomOver t₂ f) (hP : P₁.1 = P₂.1) :
    (L.nsmul t₁ n P₁).1 = (L.nsmul t₂ n P₂).1 := by
  subst ht
  rw [Subtype.ext hP]

theorem one_coe_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂) :
    (L.one t₁).1 = (L.one t₂).1 := by
  subst ht; rfl

section Compatibility₂
variable {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ C.W₀)
  (h₁ : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s j)
  (h₂ : C.U₂ s = Set.univ)
  (h₁' : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R') ⟶ C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s),
    z ≫ C.ι (Spec.map (CommRingCat.ofHom ψ) ≫ s) = C.sectionToProj (Spec.map (CommRingCat.ofHom ψ) ≫ s) j)
  (h₂' : C.U₂ (Spec.map (CommRingCat.ofHom ψ) ≫ s) = Set.univ)
  (e : C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s) ⟶ C.Z s)
  (hpb : IsPullback e (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s)) (C.f s) (Spec.map (CommRingCat.ofHom ψ)))
  (he : letI : Algebra R R' := ψ.toAlgebra; e ≫ C.ι s = C.ι (Spec.map (CommRingCat.ofHom ψ) ≫ s) ≫ ProjSpace.map R R' N)

include he in

theorem liftedSection_baseChange (j : Fin (2 * g + 1)) :
    (C.zsec (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' j).1 ≫ e = Spec.map (CommRingCat.ofHom ψ) ≫ (C.zsec s h₁ j).1 := by
  letI : Algebra R R' := ψ.toAlgebra
  rw [← cancel_mono (C.ι s), Category.assoc, he, ← Category.assoc, liftedSection_comp_eq_sectionToProj, Category.assoc, liftedSection_comp_eq_sectionToProj]
  exact C.sectionToProj_comp ψ s j

include he in

theorem law_comp {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (x y : SchemeHomOver t' (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s))) :
    ((C.law (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂').mul t' x y).1 ≫ e =
      ((C.law s h₁ h₂).mul (t' ≫ Spec.map (CommRingCat.ofHom ψ))
        ⟨x.1 ≫ e, by rw [Category.assoc, hpb.w, ← Category.assoc, x.2]⟩
        ⟨y.1 ≫ e, by rw [Category.assoc, hpb.w, ← Category.assoc, y.2]⟩).1 := by
  refine GoodReductionJacobian.RelativeGroupLaw.mul_comp_eq_mul_of_isPullback_of_one_comp_eq ψ e hpb
    (C.law s h₁ h₂) (C.law _ h₁' h₂') (C.bundle _ h₁' h₂') ?_ t' x y
  rw [(C.law_spec s h₁ h₂).1, (C.law_spec _ h₁' h₂').1]
  exact C.liftedSection_baseChange ψ s h₁ h₁' e he 0

include he h₂ h₂' hpb in
theorem nsmul_liftedSection_baseChange {R'' : Type} [CommRing R''] (χ : R' →+* R'') (n : ℕ) (j : Fin (2 * g + 1)) :
    ((C.law (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂').nsmul (Spec.map (CommRingCat.ofHom χ)) n
        (schemeHomOverComp (Spec.map (CommRingCat.ofHom χ)) (Category.comp_id _) (C.zsec _ h₁' j))).1 ≫ e =
      ((C.law s h₁ h₂).nsmul (Spec.map (CommRingCat.ofHom (χ.comp ψ))) n
        (schemeHomOverComp (Spec.map (CommRingCat.ofHom (χ.comp ψ))) (Category.comp_id _) (C.zsec s h₁ j))).1 := by
  rw [nsmul_comp_of_mul_comp (Spec.map (CommRingCat.ofHom ψ)) e hpb.w (C.law s h₁ h₂) (C.law _ h₁' h₂')
    (fun t' x y => C.law_comp ψ s h₁ h₂ h₁' h₂' e hpb he t' x y)]
  apply nsmul_coe_congr
  · rw [← Spec.map_comp]; rfl
  · simp only [pushAlong_coe, GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc]
    rw [C.liftedSection_baseChange ψ s h₁ h₁' e he j, ← Category.assoc, ← Spec.map_comp]
    rfl

include he h₂ h₂' hpb in
theorem one_comp' {R'' : Type} [CommRing R''] (χ : R' →+* R'') :
    ((C.law (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂').one (Spec.map (CommRingCat.ofHom χ))).1 ≫ e =
      ((C.law s h₁ h₂).one (Spec.map (CommRingCat.ofHom (χ.comp ψ)))).1 := by
  rw [one_comp_of_mul_comp (Spec.map (CommRingCat.ofHom ψ)) e hpb.w (C.law s h₁ h₂) (C.law _ h₁' h₂')
    (fun t' x y => C.law_comp ψ s h₁ h₂ h₁' h₂' e hpb he t' x y)]
  apply one_coe_congr
  rw [← Spec.map_comp]; rfl

include he h₂ h₂' hpb in
theorem torsionSectionIdeal_comp (n : ℕ) (i : Fin (2 * g)) :
    C.TorsionSectionIdeal (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂' n i = (C.TorsionSectionIdeal s h₁ h₂ n i).map ψ := by
  apply ideal_eq_of_forall_le_ker_iff
  intro R'' _ χ
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker χ ψ, ← C.torsionSectionIdeal_spec s h₁ h₂ n i R'' (χ.comp ψ), ← C.torsionSectionIdeal_spec _ h₁' h₂' n i R'' χ]
  constructor
  · intro h
    apply Subtype.ext
    rw [← C.nsmul_liftedSection_baseChange ψ s h₁ h₂ h₁' h₂' e hpb he χ n, ← C.one_comp' ψ s h₁ h₂ h₁' h₂' e hpb he χ, h]
  · intro h
    apply Subtype.ext
    apply hpb.hom_ext
    · rw [C.nsmul_liftedSection_baseChange ψ s h₁ h₂ h₁' h₂' e hpb he χ n, C.one_comp' ψ s h₁ h₂ h₁' h₂' e hpb he χ, h]
    · rw [(RelativeGroupLaw.nsmul _ _ _ _).2, (RelativeGroupLaw.one _ _).2]

include he h₂ h₂' hpb in
theorem I₃_comp (n : ℕ) :
    C.I₃ (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂' n = (C.I₃ s h₁ h₂ n).map ψ := by
  rw [I₃, I₃, Ideal.map_iSup]
  congr 1
  funext i
  exact C.torsionSectionIdeal_comp ψ s h₁ h₂ h₁' h₂' e hpb he n i

end Compatibility₂

section L3bot
variable {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀)
  (h₁ : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s j)
  (h₂ : C.U₂ s = Set.univ)

theorem I₃_eq_bot_iff (n : ℕ) :
    C.I₃ s h₁ h₂ n = ⊥ ↔ ∀ i : Fin (2 * g), (C.law s h₁ h₂).nsmul (𝟙 _) n (C.FamilySection s h₁ i) = (C.law s h₁ h₂).one (𝟙 _) := by
  rw [I₃, iSup_eq_bot]
  refine forall_congr' fun i => ?_
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id R)) = 𝟙 (Spec (CommRingCat.of R)) := by
    rw [CommRingCat.ofHom_id]; exact Spec.map_id _
  have hker : RingHom.ker (RingHom.id R) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  rw [← le_bot_iff, ← hker, ← C.torsionSectionIdeal_spec s h₁ h₂ n i R (RingHom.id R)]
  have hP : (GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (RingHom.id R))) (Category.comp_id _)
      (C.zsec s h₁ ⟨i.1 + 1, by omega⟩)).1 = (C.FamilySection s h₁ i).1 := by
    rw [GoodReductionJacobian.schemeHomOverComp_coe, hid, Category.id_comp]; rfl
  constructor
  · intro h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    rw [nsmul_coe_congr (C.law s h₁ h₂) hid n _ (C.FamilySection s h₁ i) hP, one_coe_congr (C.law s h₁ h₂) hid] at h'
    exact h'
  · intro h
    apply Subtype.ext
    rw [nsmul_coe_congr (C.law s h₁ h₂) hid n _ (C.FamilySection s h₁ i) hP, one_coe_congr (C.law s h₁ h₂) hid]
    exact congrArg Subtype.val h

end L3bot

theorem lifts_of_iSup_eq_bot {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀)
    (h : (⨆ j, C.SectionLiftIdeal s j) = ⊥) : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s j :=
  fun j => (C.sectionLiftIdeal_eq_bot_iff s j).mp ((iSup_eq_bot.mp h) j)

def Mem (n : ℕ) {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) : Prop :=
  ∃ (h₁ : (⨆ j, C.SectionLiftIdeal s j) = ⊥) (h₂ : C.U₂ s = Set.univ) (_ : C.I₃ s (C.lifts_of_iSup_eq_bot s h₁) h₂ n = ⊥),
    C.U₄ s (C.lifts_of_iSup_eq_bot s h₁) h₂ n = Set.univ

noncomputable def framedSec {n : ℕ} {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R)
    (j : Fin (2 * g + 1)) : Spec (CommRingCat.of R) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B) :=
  (if h : j.1 = 0 then (X.L.one (𝟙 _)).1 else (X.P ⟨j.1 - 1, by omega⟩).1) ≫ X.frame.toProj ≫ ProjSpace.map B R N

theorem framedSec_π {n : ℕ} {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R)
    (j : Fin (2 * g + 1)) : framedSec (B := B) X j ≫ ProjSpace.π B N = Spec.map (CommRingCat.ofHom (algebraMap B R)) := by
  unfold framedSec
  rw [Category.assoc, Category.assoc, (AlgebraicGeometry.ProjSpace.isPullback_map B R N).w, ← Category.assoc (X.frame.toProj),
    X.frame.toProj_π]
  split_ifs with h
  · rw [← Category.assoc, (X.L.one (𝟙 _)).2, Category.id_comp]
  · rw [← Category.assoc, (X.P _).2, Category.id_comp]

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData"

end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf)

section L4
variable {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀)
  (h₁ : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s j)
  (h₂ : C.U₂ s = Set.univ)

theorem isOpen_U₄lev (n : ℕ) (hn : IsUnit ((n : ℕ) : R))
    (hP : ∀ i, (C.law s h₁ h₂).nsmul (𝟙 (Spec (CommRingCat.of R))) n (C.FamilySection s h₁ i) =
      (C.law s h₁ h₂).one (𝟙 (Spec (CommRingCat.of R)))) :
    IsOpen (C.U₄lev s h₁ h₂ n) :=
  (GoodReductionJacobian.RelativeGroupLaw.isClopen_setOf_finComb_injective_and_forall_torsion_exists
    (C.law s h₁ h₂) (C.law_spec s h₁ h₂).2.1 (C.bundle s h₁ h₂) g (fun t => (C.isConnected_fibre_and_krullDim_eq s h₂ t).2) n hn
    (C.FamilySection s h₁) hP).isOpen

theorem U₄lev_comp {R' : Type} [CommRing R'] (ψ : R →+* R')
    (h₁' : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R') ⟶ C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s),
      z ≫ C.ι (Spec.map (CommRingCat.ofHom ψ) ≫ s) = C.sectionToProj (Spec.map (CommRingCat.ofHom ψ) ≫ s) j)
    (h₂' : C.U₂ (Spec.map (CommRingCat.ofHom ψ) ≫ s) = Set.univ)
    (n : ℕ) (hn : IsUnit ((n : ℕ) : R))
    (e : C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s) ⟶ C.Z s)
    (he : IsPullback e (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s)) (C.f s) (Spec.map (CommRingCat.ofHom ψ)))
    (hmul : ∀ {T : Scheme} (t' : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t' (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s))),
      ((C.law (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂').mul t' x y).1 ≫ e =
        ((C.law s h₁ h₂).mul (t' ≫ Spec.map (CommRingCat.ofHom ψ))
          ⟨x.1 ≫ e, by rw [Category.assoc, he.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ e, by rw [Category.assoc, he.w, ← Category.assoc, y.2]⟩).1)
    (hP : ∀ i, (C.FamilySection (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' i).1 ≫ e = Spec.map (CommRingCat.ofHom ψ) ≫ (C.FamilySection s h₁ i).1) :
    C.U₄lev (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂' n = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (C.U₄lev s h₁ h₂ n) :=
  GoodReductionJacobian.RelativeGroupLaw.setOf_finComb_injective_and_forall_torsion_exists_baseChange_eq_preimage
    (C.law s h₁ h₂) (C.law_spec s h₁ h₂).2.1 (C.bundle s h₁ h₂) g (fun t => (C.isConnected_fibre_and_krullDim_eq s h₂ t).2) n hn (C.FamilySection s h₁)
    ψ (C.law (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂') e he hmul (C.FamilySection (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁') hP

end L4
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf)

theorem range_comap_subset_preimage_iff {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    (ψ : R →+* R') (χ : R' →+* R'') (U : Set ↥(Spec (CommRingCat.of R))) :
    Set.range (PrimeSpectrum.comap χ) ⊆ (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' U ↔
      Set.range (PrimeSpectrum.comap (χ.comp ψ)) ⊆ U := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    have := h ⟨x, rfl⟩
    rwa [Set.mem_preimage, PrimeSpectrum.comap_comp] at *
  · rintro h _ ⟨x, rfl⟩
    rw [Set.mem_preimage]
    have := h ⟨x, rfl⟩
    rwa [PrimeSpectrum.comap_comp] at this

section L4lin
variable {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀)
  (h₁ : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R) ⟶ C.Z s, z ≫ C.ι s = C.sectionToProj s j)
  (h₂ : C.U₂ s = Set.univ)

theorem U₄lin_comp {R' : Type} [CommRing R'] (ψ : R →+* R')
    (h₁' : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R') ⟶ C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s),
      z ≫ C.ι (Spec.map (CommRingCat.ofHom ψ) ≫ s) = C.sectionToProj (Spec.map (CommRingCat.ofHom ψ) ≫ s) j)
    (h₂' : C.U₂ (Spec.map (CommRingCat.ofHom ψ) ≫ s) = Set.univ)
    (e : C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s) ⟶ C.Z s)
    (he : IsPullback e (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s)) (C.f s) (Spec.map (CommRingCat.ofHom ψ)))
    (heι : letI : Algebra R R' := ψ.toAlgebra
      e ≫ C.ι s = C.ι (Spec.map (CommRingCat.ofHom ψ) ≫ s) ≫ ProjSpace.map R R' N) :
    C.U₄lin (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂' = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (C.U₄lin s h₁ h₂) := by
  letI : Algebra R R' := ψ.toAlgebra
  apply HNSol.set_eq_of_forall_range_comap_subset_iff
  intro R'' _ χ
  refine Iff.trans ?_ (range_comap_subset_preimage_iff ψ χ (C.U₄lin s h₁ h₂)).symm

  let A : Scheme.{0} := Limits.pullback (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s)) (Spec.map (CommRingCat.ofHom χ))
  let gA : A ⟶ C.Z (Spec.map (CommRingCat.ofHom ψ) ≫ s) := Limits.pullback.fst _ _
  let f'' : A ⟶ Spec (CommRingCat.of R'') := Limits.pullback.snd _ _
  have hsq' : IsPullback gA f'' (C.f (Spec.map (CommRingCat.ofHom ψ) ≫ s)) (Spec.map (CommRingCat.ofHom χ)) := IsPullback.of_hasPullback _ _
  have hsq : IsPullback (gA ≫ e) f'' (C.f s) (Spec.map (CommRingCat.ofHom (χ.comp ψ))) := by
    have : Spec.map (CommRingCat.ofHom (χ.comp ψ)) = Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom ψ) := by
      rw [← Spec.map_comp]; rfl
    rw [this]
    exact IsPullback.paste_horiz hsq' he
  rw [← (C.U₄lin_spec (Spec.map (CommRingCat.ofHom ψ) ≫ s) h₁' h₂').2 R'' χ A f'' gA hsq', ← (C.U₄lin_spec s h₁ h₂).2 R'' (χ.comp ψ) A f'' (gA ≫ e) hsq]
  have hP : e ≫ (C.polPres s).toProj = (C.polPres (Spec.map (CommRingCat.ofHom ψ) ≫ s)).toProj ≫ ProjSpace.map R R' N := by
    rw [polPres_toProj, polPres_toProj]; exact heι
  exact (AlgebraicGeometry.Scheme.Modules.isSectionBasisOn_pullback_comp_iff_of_toProj_comp_eq
    (C.polPres s) (C.polPres (Spec.map (CommRingCat.ofHom ψ) ≫ s)) e hP f'' gA).symm

end L4lin
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf)

theorem isUnit_natCast_of_β {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) (n : ℕ) (hn : IsUnit ((n : ℕ) : B)) :
    IsUnit ((n : ℕ) : R) := by
  simpa only [map_natCast] using hn.map (C.β s)

theorem exists_chain (n : ℕ) (hn : IsUnit ((n : ℕ) : B)) :
    ∃ (H C₂ V₁ C₁ : Scheme.{0}) (j₄ : H ⟶ C₂) (j₃ : C₂ ⟶ V₁) (j₂ : V₁ ⟶ C₁) (j₁ : C₁ ⟶ C.W₀),
      IsOpenImmersion j₄ ∧ IsClosedImmersion j₃ ∧ IsOpenImmersion j₂ ∧ IsClosedImmersion j₁ ∧
      ∀ (R : Type) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀),
        (∃ h : Spec (CommRingCat.of R) ⟶ H, h ≫ j₄ ≫ j₃ ≫ j₂ ≫ j₁ = s) ↔ C.Mem n s := by
  classical
  refine AlgebraicGeometry.Scheme.exists_isOpenImmersion_isClosedImmersion_forall_exists_comp_eq_iff_of_ideal_of_isOpen C.W₀
    (fun R _ s => ⨆ j, C.SectionLiftIdeal s j)
    (fun R R' _ _ ψ s => by rw [Ideal.map_iSup]; exact iSup_congr fun j => C.sectionLiftIdeal_comp ψ s j)
    (fun R _ s _ => C.U₂ s)
    (fun R _ s h₁ => C.isOpen_U₂ s (C.lifts_of_iSup_eq_bot s h₁ 0))
    (fun R R' _ _ ψ s h₁ _ => C.U₂_comp ψ s (C.lifts_of_iSup_eq_bot s h₁ 0))
    (fun R _ s h₁ h₂ => C.I₃ s (C.lifts_of_iSup_eq_bot s h₁) h₂ n)
    (fun R R' _ _ ψ s h₁ h₂ h₁' h₂' => ?_)
    (fun R _ s h₁ h₂ h₃ => C.U₄ s (C.lifts_of_iSup_eq_bot s h₁) h₂ n)
    (fun R _ s h₁ h₂ h₃ => ?_)
    (fun R R' _ _ ψ s h₁ h₂ h₃ h₁' h₂' h₃' => ?_)
  ·
    obtain ⟨e, hpb, he⟩ := C.exists_cmp ψ s
    exact C.I₃_comp ψ s _ h₂ _ h₂' e hpb he n
  ·
    have hn' := C.isUnit_natCast_of_β s n hn
    exact (C.isOpen_U₄lev s _ h₂ n hn' ((C.I₃_eq_bot_iff s _ h₂ n).mp h₃)).inter (C.U₄lin_spec s _ h₂).1
  ·
    obtain ⟨e, hpb, he⟩ := C.exists_cmp ψ s
    have hn' := C.isUnit_natCast_of_β s n hn
    show C.U₄lev _ _ h₂' n ∩ C.U₄lin _ _ h₂' = (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' (C.U₄lev s _ h₂ n ∩ C.U₄lin s _ h₂)
    rw [Set.preimage_inter]
    congr 1
    · exact C.U₄lev_comp s _ h₂ ψ _ h₂' n hn' e hpb (fun t' x y => C.law_comp ψ s _ h₂ _ h₂' e hpb he t' x y)
        (fun i => C.liftedSection_baseChange ψ s _ _ e he ⟨i.1 + 1, by omega⟩)
    · exact C.U₄lin_comp s _ h₂ ψ _ h₂' e hpb he

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf)

structure FramedPt (n : ℕ) where
  pt : ∀ (R : Type) [CommRing R] [Algebra B R], FramedPolarisedAbelianScheme g N n R → Point R N hf
  iso : ∀ (R : Type) [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R),
    ∃ e : (C.Φ R (pt R X)).1 ≅ X.A, e.hom ≫ X.frame.toProj = (C.Φ R (pt R X)).2
  nat : ∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R'] (φ : R →ₐ[B] R')
    (X : FramedPolarisedAbelianScheme g N n R) (X' : FramedPolarisedAbelianScheme g N n R'),
    FramedPolarisedAbelianScheme.IsPullback φ.toRingHom X X' →
    (pt R' X').I = Ideal.map (MvPolynomial.map φ.toRingHom) (pt R X).I

variable {n : ℕ} (F : C.FramedPt n)

noncomputable def framedDatum {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R) :
    {y : (Spec (CommRingCat.of R) ⟶ C.Hilb) ×
        (Fin (2 * g + 1) → (Spec (CommRingCat.of R) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))) //
      ∀ i, y.2 i ≫ ProjSpace.π B N = Spec.map (CommRingCat.ofHom (algebraMap B R))} :=
  ⟨(C.ptH R (F.pt R X), fun j => framedSec (B := B) X j), fun j => framedSec_π (B := B) X j⟩

noncomputable def ptW {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R) :
    {s : Spec (CommRingCat.of R) ⟶ C.W₀ // s ≫ C.πW = Spec.map (CommRingCat.ofHom (algebraMap B R))} :=
  Classical.choose ((C.hW R).2 (C.framedDatum F X))

theorem ptW_prH {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R) :
    (C.ptW F X).1 ≫ C.prH = C.ptH R (F.pt R X) := by
  have h := Classical.choose_spec ((C.hW R).2 (C.framedDatum F X))
  exact congrArg (fun y => y.1.1) h

theorem ptW_prY {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R) (j : Fin (2 * g + 1)) :
    (C.ptW F X).1 ≫ C.prY j = framedSec (B := B) X j := by
  have h := Classical.choose_spec ((C.hW R).2 (C.framedDatum F X))
  exact congrFun (congrArg (fun y => y.1.2) h) j

theorem q_ptW {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R) :
    C.q (C.ptW F X).1 = F.pt R X := by
  rw [q, ptW_prH, Equiv.symm_apply_apply]

theorem ptW_eq_iff {R : Type} [CommRing R] [Algebra B R] (X X' : FramedPolarisedAbelianScheme g N n R) :
    (C.ptW F X).1 = (C.ptW F X').1 ↔ F.pt R X = F.pt R X' ∧ ∀ j, framedSec (B := B) X j = framedSec (B := B) X' j := by
  constructor
  · intro h
    refine ⟨(C.ptH R).injective ?_, fun j => ?_⟩
    · rw [← ptW_prH, ← ptW_prH, h]
    · rw [← ptW_prY, ← ptW_prY, h]
  · rintro ⟨hq, hy⟩
    have : C.ptW F X = C.ptW F X' := (C.hW R).1 (by
      apply Subtype.ext; apply Prod.ext
      · show (C.ptW F X).1 ≫ C.prH = (C.ptW F X').1 ≫ C.prH; rw [ptW_prH, ptW_prH, hq]
      · funext j; show (C.ptW F X).1 ≫ C.prY j = (C.ptW F X').1 ≫ C.prY j; rw [ptW_prY, ptW_prY, hy])
    rw [this]

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf) {n : ℕ} (F : C.FramedPt n)

noncomputable def framedOf {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶ C.W₀) (hn : IsUnit ((n : ℕ) : R))
    (hs : C.Mem n s)

    (hid : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules) {m : ℕ} (σ : Fin m → Γ(M, ⊤)),
      Scheme.Modules.IsSectionBasisOn f ((Scheme.Modules.pullback (𝟙 X)).obj M) ((𝟙 X) ⁻¹ᵁ ⊤)
          (fun i => Scheme.Modules.pullbackLocalSection (𝟙 X) (σ i)) →
        Scheme.Modules.IsSectionBasis f M σ) :
    FramedPolarisedAbelianScheme g N n R := by
  classical
  have h₁ := hs.fst
  have h₂ := hs.snd.fst
  have h₃ := hs.snd.snd.fst
  have h₄ := hs.snd.snd.snd
  let hl := C.lifts_of_iSup_eq_bot s h₁
  have hlev : C.U₄lev s hl h₂ n = Set.univ := Set.univ_subset_iff.mp (h₄ ▸ Set.inter_subset_left)
  have hlin : C.U₄lin s hl h₂ = Set.univ := Set.univ_subset_iff.mp (h₄ ▸ Set.inter_subset_right)
  have hbasis : Scheme.Modules.IsSectionBasis (C.f s) (C.polMod s) (C.polPres s).σ := by
    apply hid
    refine ((C.U₄lin_spec s hl h₂).2 R (RingHom.id R) (C.Z s) (C.f s) (𝟙 _) ?_).mpr ?_
    · simpa using IsPullback.of_horiz_isIso ⟨by simp⟩
    · rw [hlin]; exact Set.subset_univ _
  exact
  { A := C.Z s
    f := C.f s
    L := C.law s hl h₂
    comm := (C.law_spec s hl h₂).2.1
    bundle := C.bundle s hl h₂
    dim_fibre := fun t => (C.isConnected_fibre_and_krullDim_eq s h₂ t).2
    P := C.FamilySection s hl
    P_torsion := (C.I₃_eq_bot_iff s hl h₂ n).mp h₃
    P_indep := fun k _ _ sk c c' hcc' =>
      ((Set.eq_univ_iff_forall.mp hlev) ⟨RingHom.ker sk, RingHom.ker_isPrime sk⟩ k sk rfl).1 c c' hcc'
    P_span := fun k _ _ sk Q hQ =>
      ((Set.eq_univ_iff_forall.mp hlev) ⟨RingHom.ker sk, RingHom.ker_isPrime sk⟩ k sk rfl).2 Q hQ
    pol := C.polMod s
    pol_isInvertible := C.polMod_isInvertible s
    pol_veryAmple := C.polMod_closedImmersionBySections s
    pol_finrank := fun k _ _ sk =>
      (GoodReductionJacobian.AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero
        (C.law s hl h₂) (C.bundle s hl h₂) (C.polMod s) (C.polMod_isInvertible s)
        (C.polMod_closedImmersionBySections s)).2.2.2 (C.polPres s).σ hbasis k sk
    frame := C.polPres s
    frame_isClosedImmersion := by rw [polPres_toProj]; infer_instance
    frame_basis := hbasis }

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf) {n : ℕ} (F : C.FramedPt n)

theorem projSpaceMap_eq_of_algebraMap_eq {R : Type} [CommRing R] (i₁ i₂ : Algebra B R)
    (h : ∀ b, @algebraMap B R _ _ i₁ b = @algebraMap B R _ _ i₂ b) (N : ℕ) :
    @ProjSpace.map B _ R _ i₁ N = @ProjSpace.map B _ R _ i₂ N := by
  have : i₁ = i₂ := Algebra.algebra_ext i₁ i₂ h
  subst this; rfl

theorem β_eq_algebraMap {R : Type} [CommRing R] [Algebra B R]
    (s : {s : Spec (CommRingCat.of R) ⟶ C.W₀ // s ≫ C.πW = Spec.map (CommRingCat.ofHom (algebraMap B R))}) :
    C.β s.1 = algebraMap B R := by
  have h : Spec.map (CommRingCat.ofHom (C.β s.1)) = Spec.map (CommRingCat.ofHom (algebraMap B R)) := by
    rw [specMap_β, s.2]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem ptW_framedOf {R : Type} [CommRing R] [Algebra B R]
    (s : {s : Spec (CommRingCat.of R) ⟶ C.W₀ // s ≫ C.πW = Spec.map (CommRingCat.ofHom (algebraMap B R))})
    (hn : IsUnit ((n : ℕ) : R)) (hs : C.Mem n s.1)
    (hid : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules) {m : ℕ} (σ : Fin m → Γ(M, ⊤)),
      Scheme.Modules.IsSectionBasisOn f ((Scheme.Modules.pullback (𝟙 X)).obj M) ((𝟙 X) ⁻¹ᵁ ⊤)
          (fun i => Scheme.Modules.pullbackLocalSection (𝟙 X) (σ i)) →
        Scheme.Modules.IsSectionBasis f M σ) :
    (C.ptW F (C.framedOf s.1 hn hs hid)).1 = s.1 := by
  classical
  let X := C.framedOf s.1 hn hs hid
  have hframe : X.frame.toProj = C.ι s.1 := C.polPres_toProj s.1

  have hq : F.pt R X = C.q s.1 := by
    obtain ⟨e, he⟩ := F.iso R X
    exact C.Φ_inj R _ _ ⟨e, by rw [← he, hframe]; rfl⟩

  have key : C.ptW F X = s := (C.hW R).1 (by
    apply Subtype.ext; apply Prod.ext
    · show (C.ptW F X).1 ≫ C.prH = s.1 ≫ C.prH
      rw [ptW_prH, hq, q, Equiv.apply_symm_apply]
    · funext j
      show (C.ptW F X).1 ≫ C.prY j = s.1 ≫ C.prY j
      rw [ptW_prY]
      have hmap := projSpaceMap_eq_of_algebraMap_eq (B := B) (inferInstance) (C.β s.1).toAlgebra
        (fun b => by rw [C.β_eq_algebraMap s]; rfl) N
      have hsec : (if h : j.1 = 0 then (X.L.one (𝟙 _)).1 else (X.P ⟨j.1 - 1, by omega⟩).1) =
          (C.zsec s.1 (C.lifts_of_iSup_eq_bot s.1 hs.fst) j).1 := by
        split_ifs with h
        · have h0 : j = 0 := Fin.ext h
          subst h0
          show ((C.law s.1 (C.lifts_of_iSup_eq_bot s.1 hs.fst) hs.snd.fst).one (𝟙 _)).1 = _
          rw [(C.law_spec s.1 (C.lifts_of_iSup_eq_bot s.1 hs.fst) hs.snd.fst).1]
        · show (C.FamilySection s.1 (C.lifts_of_iSup_eq_bot s.1 hs.fst) ⟨j.1 - 1, _⟩).1 = _
          simp only [FamilySection]
          congr 2; ext; simp only; omega
      show framedSec (B := B) X j = s.1 ≫ C.prY j
      unfold framedSec
      rw [hsec, hmap, hframe, ← Category.assoc]
      have hz := C.liftedSection_comp_eq_sectionToProj s.1 (C.lifts_of_iSup_eq_bot s.1 hs.fst) j
      have hy := C.sectionToProj_map s.1 j
      exact (congrArg (fun t => t ≫ _) hz).trans hy)
  rw [key]

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf)
variable {n : ℕ} (F : C.FramedPt n)

noncomputable def framedSecR {R : Type} [CommRing R] (X : FramedPolarisedAbelianScheme g N n R) (j : Fin (2 * g + 1)) :
    Spec (CommRingCat.of R) ⟶ X.A :=
  if h : j.1 = 0 then (X.L.one (𝟙 _)).1 else (X.P ⟨j.1 - 1, by omega⟩).1

theorem framedSecR_f {R : Type} [CommRing R] (X : FramedPolarisedAbelianScheme g N n R) (j : Fin (2 * g + 1)) :
    framedSecR X j ≫ X.f = 𝟙 _ := by
  unfold framedSecR
  split_ifs with h
  · exact (X.L.one (𝟙 _)).2
  · exact (X.P _).2

theorem framedSec_eq {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R) (j : Fin (2 * g + 1)) :
    framedSec (B := B) X j = framedSecR X j ≫ X.frame.toProj ≫ ProjSpace.map B R N := by
  unfold framedSec framedSecR
  split_ifs <;> rfl

theorem framedSec_eq_iff {R : Type} [CommRing R] [Algebra B R] (X X' : FramedPolarisedAbelianScheme g N n R)
    (j : Fin (2 * g + 1)) :
    framedSec (B := B) X j = framedSec (B := B) X' j ↔
      framedSecR X j ≫ X.frame.toProj = framedSecR X' j ≫ X'.frame.toProj := by
  rw [framedSec_eq, framedSec_eq]
  constructor
  · intro h
    apply (AlgebraicGeometry.ProjSpace.isPullback_map B R N).hom_ext
    · simpa only [Category.assoc] using h
    · rw [Category.assoc, X.frame.toProj_π, framedSecR_f, Category.assoc, X'.frame.toProj_π, framedSecR_f]
  · intro h
    simp only [← Category.assoc]
    rw [h]

theorem ptW_eq_iff_embedded {R : Type} [CommRing R] [Algebra B R] (X X' : FramedPolarisedAbelianScheme g N n R) :
    (C.ptW F X).1 = (C.ptW F X').1 ↔
      ∃ (e₀ : X.A ≅ X'.A), e₀.hom ≫ X'.f = X.f ∧ e₀.hom ≫ X'.frame.toProj = X.frame.toProj ∧
        (X.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X.frame.toProj =
          (X'.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X'.frame.toProj ∧
        ∀ i, (X.P i).1 ≫ X.frame.toProj = (X'.P i).1 ≫ X'.frame.toProj := by
  rw [ptW_eq_iff]
  constructor
  · rintro ⟨hq, hy⟩

    have key : ∀ (p p' : Point R N hf), p = p' →
        (∃ e : (C.Φ R p).1 ≅ X.A, e.hom ≫ X.frame.toProj = (C.Φ R p).2) →
        (∃ e' : (C.Φ R p').1 ≅ X'.A, e'.hom ≫ X'.frame.toProj = (C.Φ R p').2) →
        ∃ e₀ : X.A ≅ X'.A, e₀.hom ≫ X'.frame.toProj = X.frame.toProj := by
      rintro p p' rfl ⟨e, he⟩ ⟨e', he'⟩
      refine ⟨e.symm ≪≫ e', ?_⟩
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, he', ← he, Iso.inv_hom_id_assoc]
    obtain ⟨e₀, he₀⟩ := key _ _ hq (F.iso R X) (F.iso R X')
    refine ⟨e₀, ?_, he₀, ?_, fun i => ?_⟩
    · rw [← X'.frame.toProj_π, ← Category.assoc, he₀, X.frame.toProj_π]
    · have h0 := (framedSec_eq_iff (B := B) X X' ⟨0, by omega⟩).mp (hy _)
      simpa only [framedSecR, dif_pos] using h0
    · have hi := (framedSec_eq_iff (B := B) X X' ⟨i.1 + 1, by omega⟩).mp (hy _)
      simp only [framedSecR, Nat.add_eq_zero_iff, one_ne_zero, and_false, dif_neg, not_false_eq_true,
        Nat.add_sub_cancel, Fin.eta] at hi
      exact hi
  · rintro ⟨e₀, -, he₀, h0, hP⟩
    refine ⟨?_, fun j => ?_⟩
    · obtain ⟨e, he⟩ := F.iso R X
      obtain ⟨e', he'⟩ := F.iso R X'
      apply C.Φ_inj R
      refine ⟨e ≪≫ e₀ ≪≫ e'.symm, ?_⟩
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, ← he', Iso.inv_hom_id_assoc, he₀, he]
    · apply (framedSec_eq_iff (B := B) X X' j).mpr
      unfold framedSecR
      split_ifs with hj
      · exact h0
      · exact hP _

theorem framedSec_comp {R R' : Type} [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R'] (φ : R →ₐ[B] R')
    (X : FramedPolarisedAbelianScheme g N n R) (X' : FramedPolarisedAbelianScheme g N n R')
    (h : FramedPolarisedAbelianScheme.IsPullback φ.toRingHom X X') (j : Fin (2 * g + 1)) :
    framedSec (B := B) X' j = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ framedSec (B := B) X j := by
  letI : Algebra R R' := φ.toRingHom.toAlgebra
  haveI : IsScalarTower B R R' := IsScalarTower.of_algebraMap_eq (fun b => (φ.commutes b).symm)
  obtain ⟨gA, hg, hmul, hP, -, hframe⟩ := h

  have hsec : framedSecR X' j ≫ gA = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ framedSecR X j := by
    unfold framedSecR
    split_ifs with hj
    · rw [one_comp_of_mul_comp (Spec.map (CommRingCat.ofHom φ.toRingHom)) gA hg.w X.L X'.L hmul (𝟙 _),
        one_coe_congr X.L (Category.id_comp _ |>.trans (Category.comp_id _).symm),
        ← congrArg Subtype.val (X.L.one_natural (𝟙 _) (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ 𝟙 _)
          (Spec.map (CommRingCat.ofHom φ.toRingHom)) rfl),
        GoodReductionJacobian.schemeHomOverComp_coe]
    · exact hP _
  rw [framedSec_eq, framedSec_eq, ← map_comp_map B R R' N]
  slice_lhs 2 3 => rw [hframe]
  simp only [Category.assoc]
  rw [← Category.assoc (framedSecR X' j) gA, hsec, Category.assoc]

theorem ptW_naturality {R R' : Type} [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R'] (φ : R →ₐ[B] R')
    (X : FramedPolarisedAbelianScheme g N n R) (X' : FramedPolarisedAbelianScheme g N n R')
    (h : FramedPolarisedAbelianScheme.IsPullback φ.toRingHom X X') :
    (C.ptW F X').1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (C.ptW F X).1 := by
  have hφB : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap B R)) =
      Spec.map (CommRingCat.ofHom (algebraMap B R')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hc : φ.toRingHom.comp (algebraMap B R) = algebraMap B R' := RingHom.ext fun b => φ.commutes b
    rw [hc]
  let s' : {s : Spec (CommRingCat.of R') ⟶ C.W₀ // s ≫ C.πW = Spec.map (CommRingCat.ofHom (algebraMap B R'))} :=
    ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (C.ptW F X).1, by rw [Category.assoc, (C.ptW F X).2, hφB]⟩
  suffices hs : C.ptW F X' = s' from congrArg Subtype.val hs
  apply (C.hW R').1
  apply Subtype.ext
  apply Prod.ext
  · show (C.ptW F X').1 ≫ C.prH = (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (C.ptW F X).1) ≫ C.prH
    rw [ptW_prH, Category.assoc, ptW_prH]
    exact (C.ptH_nat R R' φ.toRingHom (F.pt R X) (F.pt R' X')).mp (F.nat R R' φ X X' h)
  · funext j
    show (C.ptW F X').1 ≫ C.prY j = (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (C.ptW F X).1) ≫ C.prY j
    rw [ptW_prY, Category.assoc, ptW_prY]
    exact framedSec_comp (B := B) φ X X' h j

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol

theorem subsingleton_of_framed (g N n : ℕ) (hP : ¬ ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) =
        (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (d : ℚ))
    (R : Type) [CommRing R] (X : FramedPolarisedAbelianScheme g N n R) : Subsingleton R := by
  by_contra hR
  haveI : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  exact (AlgebraicGeometry.FramedPolarisedAbelianScheme.isEmpty_of_not_exists_hilbertPolynomial g N n hP R).false X

theorem holeE (g N n : ℕ) (B : Type) [CommRing B] (hP : ¬ ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) =
        (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (d : ℚ)) :
    ∃ (H : Scheme.{0}) (M : ℕ)
      (j : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) B))
      (_ : IsImmersion j) (_ : LocallyOfFiniteType j) (_ : QuasiCompact j)
      (pt : ∀ (R : Type) [CommRing R] [Algebra B R],
        FramedPolarisedAbelianScheme g N n R →
          {h : Spec (CommRingCat.of R) ⟶ H // h ≫ j ≫ ProjSpace.π B M = Spec.map (CommRingCat.ofHom (algebraMap B R))}),
      (∀ (R : Type) [CommRing R] [Algebra B R] (h : Spec (CommRingCat.of R) ⟶ H)
          (_ : h ≫ j ≫ ProjSpace.π B M = Spec.map (CommRingCat.ofHom (algebraMap B R))),
          ∃ X : FramedPolarisedAbelianScheme g N n R, (pt R X).1 = h) ∧
      (∀ (R : Type) [CommRing R] [Algebra B R] (X X' : FramedPolarisedAbelianScheme g N n R),
          (pt R X).1 = (pt R X').1 ↔
            ∃ (e₀ : X.A ≅ X'.A), e₀.hom ≫ X'.f = X.f ∧ e₀.hom ≫ X'.frame.toProj = X.frame.toProj ∧
              (X.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X.frame.toProj =
                (X'.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X'.frame.toProj ∧
              ∀ i, (X.P i).1 ≫ X.frame.toProj = (X'.P i).1 ≫ X'.frame.toProj) ∧
      (∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R'] (φ : R →ₐ[B] R')
          (X : FramedPolarisedAbelianScheme g N n R) (X' : FramedPolarisedAbelianScheme g N n R'),
          FramedPolarisedAbelianScheme.IsPullback φ.toRingHom X X' →
            (pt R' X').1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt R X).1) := by
  classical

  refine ⟨∅, 0, Scheme.emptyTo _, inferInstance, inferInstance, inferInstance, fun R _ _ X => ?pt, ?surj, ?inj, ?nat⟩
  ·
    haveI : Subsingleton R := subsingleton_of_framed g N n hP R X
    haveI : IsEmpty ↥(Spec (CommRingCat.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact ⟨(isInitialOfIsEmpty (X := Spec (CommRingCat.of R))).to _, (isInitialOfIsEmpty (X := Spec (CommRingCat.of R))).hom_ext _ _⟩
  · intro R _ _ h _
    haveI : IsEmpty ↥(Spec (CommRingCat.of R)) := Function.isEmpty h.base
    haveI : Subsingleton R := by
      by_contra hR
      haveI : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
      exact (‹IsEmpty ↥(Spec (CommRingCat.of R))›).false (Nonempty.some (inferInstance : Nonempty (PrimeSpectrum R)))
    obtain ⟨X⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.nonempty_of_subsingleton g N n R
    exact ⟨X, (isInitialOfIsEmpty (X := Spec (CommRingCat.of R))).hom_ext _ _⟩
  · intro R _ _ X X'
    haveI : Subsingleton R := subsingleton_of_framed g N n hP R X
    haveI hE : IsEmpty ↥(Spec (CommRingCat.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    haveI hA : IsEmpty ↥X.A := Function.isEmpty X.f.base
    haveI hA' : IsEmpty ↥X'.A := Function.isEmpty X'.f.base
    refine iff_of_true ((isInitialOfIsEmpty (X := Spec (CommRingCat.of R))).hom_ext _ _) ?_
    let e₀ : X.A ≅ X'.A :=
      { hom := (isInitialOfIsEmpty (X := X.A)).to _
        inv := (isInitialOfIsEmpty (X := X'.A)).to _
        hom_inv_id := (isInitialOfIsEmpty (X := X.A)).hom_ext _ _
        inv_hom_id := (isInitialOfIsEmpty (X := X'.A)).hom_ext _ _ }
    refine ⟨e₀, (isInitialOfIsEmpty (X := X.A)).hom_ext _ _, (isInitialOfIsEmpty (X := X.A)).hom_ext _ _,
      (isInitialOfIsEmpty (X := Spec (CommRingCat.of R))).hom_ext _ _, fun i => ?_⟩
    exact (isInitialOfIsEmpty (X := Spec (CommRingCat.of R))).hom_ext _ _
  · intro R R' _ _ _ _ φ X X' _
    haveI : Subsingleton R' := subsingleton_of_framed g N n hP R' X'
    haveI : IsEmpty ↥(Spec (CommRingCat.of R')) := inferInstanceAs (IsEmpty (PrimeSpectrum R'))
    exact (isInitialOfIsEmpty (X := Spec (CommRingCat.of R'))).hom_ext _ _

end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol

theorem isImmersion_locallyOfFiniteType_quasiCompact_comp {B : Type} [CommRing B] [IsNoetherianRing B] {M : ℕ}
    {H C₂ V₁ C₁ W₀ : Scheme.{0}}
    (j₄ : H ⟶ C₂) [IsOpenImmersion j₄] (j₃ : C₂ ⟶ V₁) [IsClosedImmersion j₃]
    (j₂ : V₁ ⟶ C₁) [IsOpenImmersion j₂] (j₁ : C₁ ⟶ W₀) [IsClosedImmersion j₁]
    (jW : W₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) B)) [IsClosedImmersion jW] :
    IsImmersion (j₄ ≫ j₃ ≫ j₂ ≫ j₁ ≫ jW) ∧ LocallyOfFiniteType (j₄ ≫ j₃ ≫ j₂ ≫ j₁ ≫ jW) ∧
      QuasiCompact (j₄ ≫ j₃ ≫ j₂ ≫ j₁ ≫ jW) := by

  haveI : IsLocallyNoetherian (Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) B)) :=
    LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π B M)
  haveI : IsLocallyNoetherian W₀ := LocallyOfFiniteType.isLocallyNoetherian jW
  haveI : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian j₁
  haveI : IsLocallyNoetherian V₁ := LocallyOfFiniteType.isLocallyNoetherian j₂
  haveI : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian j₃
  haveI : QuasiCompact j₄ := inferInstance
  haveI : QuasiCompact j₂ := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

section FramedPtConstr

variable {B : Type} [CommRing B] {N g : ℕ} (P : Polynomial ℚ) (m : ℕ) (C : HilbertEmbeddingData B N g (hilbertFunctionOf N P m)) (n : ℕ)
  (hFH : ∀ (R : Type) [CommRing R] (Xf : FramedPolarisedAbelianScheme g N n R),
      ∃ q : Point R N (hilbertFunctionOf N P m), ∀ (d : ℕ), m ≤ d →
        ∀ (F : MvPolynomial (Fin (N + 1)) R) (hF : F.IsHomogeneous d),
          (F ∈ q.I ↔ ∀ i : Fin (N + 1),
            Xf.frame.toProj.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0))
  (hΦ5 : ∀ (A : Type) [CommRing A] (p : Point A N (hilbertFunctionOf N P m)) (d : ℕ), m ≤ d →
      ∀ (F : MvPolynomial (Fin (N + 1)) A) (hF : F.IsHomogeneous d),
        (F ∈ p.I ↔ ∀ i : Fin (N + 1),
            (C.Φ A p).2.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0))
  (hLiftUniqueness : ∀ (A : Type) [CommRing A] (Z Z' : Scheme.{0})
      (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
      (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)),
      IsClosedImmersion ι → IsClosedImmersion ι' →
      (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (N + 1)) A) (hF : F.IsHomogeneous d),
        ((∀ i : Fin (N + 1),
            ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0) ↔ (∀ i : Fin (N + 1),
            ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0))) →
      ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

noncomputable def associatedPoint₂ (R : Type) [CommRing R] (Xf : FramedPolarisedAbelianScheme g N n R) : Point R N (hilbertFunctionOf N P m) :=
  (hFH R Xf).choose

theorem framedPoint_spec (R : Type) [CommRing R] (Xf : FramedPolarisedAbelianScheme g N n R) :
    ∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (N + 1)) R) (hF : F.IsHomogeneous d),
      (F ∈ (associatedPoint₂ P m n hFH R Xf).I ↔ ∀ i : Fin (N + 1),
            Xf.frame.toProj.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0) :=
  (hFH R Xf).choose_spec

include hΦ5 hLiftUniqueness in

theorem exists_iso_fpt (R : Type) [CommRing R] (Xf : FramedPolarisedAbelianScheme g N n R) :
    ∃ e : (C.Φ R (associatedPoint₂ P m n hFH R Xf)).1 ≅ Xf.A, e.hom ≫ Xf.frame.toProj = (C.Φ R (associatedPoint₂ P m n hFH R Xf)).2 :=
  hLiftUniqueness R _ _ (C.Φ R (associatedPoint₂ P m n hFH R Xf)).2 Xf.frame.toProj (C.Φ_closed R _).1 Xf.frame_isClosedImmersion
    (fun d hd F hF => ((hΦ5 R _ d hd F hF).symm.trans (framedPoint_spec P m n hFH R Xf d hd F hF)))

theorem isPullback_over_projSpace {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    {Z Z' : Scheme.{0}} (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R')) (e : Z' ⟶ Z)
    (hsq : IsPullback e (ι' ≫ ProjSpace.π R' N) (ι ≫ ProjSpace.π R N) (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (hcomp : e ≫ ι = ι' ≫ ProjSpace.map R R' N) :
    IsPullback e ι' ι (ProjSpace.map R R' N) :=
  IsPullback.of_bot (by simpa only [Category.assoc] using hsq) hcomp (AlgebraicGeometry.ProjSpace.isPullback_map R R' N)

include hΦ5 hLiftUniqueness in

theorem fpt_ideal_eq_map_of_isPullback (R R' : Type) [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R'] (φ : R →ₐ[B] R')
    (Xf : FramedPolarisedAbelianScheme g N n R) (Xf' : FramedPolarisedAbelianScheme g N n R')
    (hX : FramedPolarisedAbelianScheme.IsPullback φ.toRingHom Xf Xf') :
    (associatedPoint₂ P m n hFH R' Xf').I = Ideal.map (MvPolynomial.map φ.toRingHom) (associatedPoint₂ P m n hFH R Xf).I := by
  letI : Algebra R R' := φ.toRingHom.toAlgebra
  obtain ⟨y, hy⟩ := C.ptH_map R R' φ.toRingHom (associatedPoint₂ P m n hFH R Xf)
  rw [← hy]
  congr 1
  symm

  obtain ⟨ebc, hpb, hcomp⟩ := C.Map_baseChange₃ R R' (associatedPoint₂ P m n hFH R Xf) y hy
  obtain ⟨eR, heR⟩ := exists_iso_fpt P m C n hFH hΦ5 hLiftUniqueness R Xf
  obtain ⟨eR', heR'⟩ := exists_iso_fpt P m C n hFH hΦ5 hLiftUniqueness R' Xf'
  obtain ⟨gA, hg, -, -, -, hframe⟩ := hX
  apply C.Φ_inj R' y (associatedPoint₂ P m n hFH R' Xf')

  have sq1 : IsPullback (ebc ≫ eR.hom) (C.Φ R' y).2 Xf.frame.toProj (ProjSpace.map R R' N) := by
    have h0 : IsPullback ebc (C.Φ R' y).2 (C.Φ R (associatedPoint₂ P m n hFH R Xf)).2 (ProjSpace.map R R' N) :=
      isPullback_over_projSpace _ _ ebc hpb hcomp

    refine IsPullback.of_iso h0 (Iso.refl _) eR (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp [heR]
    · simp
  have sq2 : IsPullback gA Xf'.frame.toProj Xf.frame.toProj (ProjSpace.map R R' N) := by
    refine isPullback_over_projSpace _ _ gA ?_ hframe.symm
    rw [Xf'.frame.toProj_π, Xf.frame.toProj_π]; exact hg

  let E : (C.Φ R' y).1 ≅ Xf'.A := sq1.isoIsPullback _ _ sq2
  have hE : E.hom ≫ Xf'.frame.toProj = (C.Φ R' y).2 := IsPullback.isoIsPullback_hom_snd _ _ _ _
  exact ⟨E ≪≫ eR'.symm, by rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← heR', Iso.inv_hom_id_assoc, hE]⟩

noncomputable def framedPt : C.FramedPt n :=
  ⟨fun R _ _ Xf => associatedPoint₂ P m n hFH R Xf, fun R _ _ Xf => exists_iso_fpt P m C n hFH hΦ5 hLiftUniqueness R Xf,
    fun R R' _ _ _ _ φ Xf Xf' hX => fpt_ideal_eq_map_of_isPullback P m C n hFH hΦ5 hLiftUniqueness R R' φ Xf Xf' hX⟩

end FramedPtConstr
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf)

theorem Φ_congr {R : Type} [CommRing R] {p p' : Point R N hf} (h : p = p') :
    ∃ e : (C.Φ R p).1 ≅ (C.Φ R p').1, e.hom ≫ (C.Φ R p').2 = (C.Φ R p).2 := by
  subst h; exact ⟨Iso.refl _, Category.id_comp _⟩

variable {n : ℕ} (F : C.FramedPt n)

section PT
variable {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R)

noncomputable def eX : C.Z (C.ptW F X).1 ≅ X.A :=
  (C.Φ_congr (C.q_ptW F X)).choose ≪≫ (F.iso R X).choose

theorem eX_toProj : (C.eX F X).hom ≫ X.frame.toProj = C.ι (C.ptW F X).1 := by
  show ((C.Φ_congr (C.q_ptW F X)).choose.hom ≫ (F.iso R X).choose.hom) ≫ X.frame.toProj = _
  rw [Category.assoc, (F.iso R X).choose_spec, (C.Φ_congr (C.q_ptW F X)).choose_spec]; rfl

theorem eX_f : (C.eX F X).hom ≫ X.f = C.f (C.ptW F X).1 := by
  rw [← X.frame.toProj_π, ← Category.assoc, eX_toProj]; rfl

theorem eX_inv_ι : (C.eX F X).inv ≫ C.ι (C.ptW F X).1 = X.frame.toProj := by
  rw [← eX_toProj, Iso.inv_hom_id_assoc]

theorem β_ptW : C.β (C.ptW F X).1 = algebraMap B R := by
  have h : Spec.map (CommRingCat.ofHom (C.β (C.ptW F X).1)) = Spec.map (CommRingCat.ofHom (algebraMap B R)) := by
    rw [specMap_β]; exact (C.ptW F X).2
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem algebra_eq_ptW : (C.β (C.ptW F X).1).toAlgebra = (inferInstance : Algebra B R) :=
  Algebra.algebra_ext _ _ fun r => by rw [RingHom.algebraMap_toAlgebra, β_ptW]

noncomputable def secX (j : Fin (2 * g + 1)) : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) X.f :=
  if h : j.1 = 0 then X.L.one (𝟙 _) else X.P ⟨j.1 - 1, by omega⟩

theorem framedSec_eq_secX (j : Fin (2 * g + 1)) :
    framedSec (B := B) X j = (secX X j).1 ≫ X.frame.toProj ≫ ProjSpace.map B R N := by
  unfold framedSec secX
  split_ifs <;> rfl

theorem sectionToProj_ptW (j : Fin (2 * g + 1)) : C.sectionToProj (C.ptW F X).1 j = (secX X j).1 ≫ X.frame.toProj := by
  have hm := C.sectionToProj_map (C.ptW F X).1 j
  rw [algebra_eq_ptW] at hm
  apply (AlgebraicGeometry.ProjSpace.isPullback_map B R N).hom_ext
  · rw [hm, ptW_prY, framedSec_eq_secX, Category.assoc]
  · rw [sectionToProj_π, Category.assoc, X.frame.toProj_π, (secX X j).2]

theorem iSup_sectionLiftIdeal_ptW_eq_bot : (⨆ j, C.SectionLiftIdeal (C.ptW F X).1 j) = ⊥ := by
  rw [iSup_eq_bot]
  intro j
  rw [sectionLiftIdeal_eq_bot_iff, sectionToProj_ptW]
  exact ⟨(secX X j).1 ≫ (C.eX F X).inv, by rw [Category.assoc, eX_inv_ι]⟩

theorem liftedSection_ptW_eq (j : Fin (2 * g + 1)) :
    (C.zsec (C.ptW F X).1 (C.lifts_of_iSup_eq_bot _ (C.iSup_sectionLiftIdeal_ptW_eq_bot F X)) j).1 = (secX X j).1 ≫ (C.eX F X).inv := by
  apply (inferInstance : Mono (C.ι (C.ptW F X).1)).right_cancellation
  rw [C.liftedSection_comp_eq_sectionToProj, sectionToProj_ptW, Category.assoc, eX_inv_ι]

end PT
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf) {n : ℕ} (F : C.FramedPt n)

section PT2
variable {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R)

theorem specMap_id_eq (R : Type) [CommRing R] :
    Spec.map (CommRingCat.ofHom (RingHom.id R)) = 𝟙 (Spec (CommRingCat.of R)) := by
  rw [CommRingCat.ofHom_id]; exact Spec.map_id _

theorem isPullback_eX_inv :
    IsPullback (C.eX F X).inv X.f (C.f (C.ptW F X).1) (Spec.map (CommRingCat.ofHom (RingHom.id R))) := by
  rw [specMap_id_eq]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← eX_f, Iso.inv_hom_id_assoc]⟩

theorem isPullback_eX_hom :
    IsPullback (C.eX F X).hom (C.f (C.ptW F X).1) X.f (Spec.map (CommRingCat.ofHom (RingHom.id R))) := by
  rw [specMap_id_eq]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, eX_f]⟩

theorem h₂_ptW : C.U₂ (C.ptW F X).1 = Set.univ := by
  have key := (GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
    (C.f (C.ptW F X).1) (C.hproj_f _) g (C.secOf _ (C.lifts_of_iSup_eq_bot _ (C.iSup_sectionLiftIdeal_ptW_eq_bot F X) 0))).2 R (RingHom.id R)
    X.A X.f (C.eX F X).inv (C.isPullback_eX_inv F X)
  have huniv : {s : ↥(Spec (CommRingCat.of R)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
      RingHom.ker x = s.asIdeal →
      Smooth (pullback.snd X.f (Spec.map (CommRingCat.ofHom x))) ∧
      IrreducibleSpace ↥(pullback X.f (Spec.map (CommRingCat.ofHom x))) ∧
      topologicalKrullDim ↥(pullback X.f (Spec.map (CommRingCat.ofHom x))) = g ∧
      Nonempty (RelativeGroupLaw k (pullback.snd X.f (Spec.map (CommRingCat.ofHom x))))} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun t k _ _ x hx =>
      GoodReductionJacobian.AbelianSchemePropertyBundle.smooth_irreducibleSpace_geometricFibre_of_topologicalKrullDim_eq
        X.L X.bundle g X.dim_fibre t k x hx
  rw [huniv, specMap_id_eq] at key
  show {t | _} = Set.univ
  rw [key]
  ext t
  simp

theorem exists_lift_sectionToProj_ptW : ∀ j : Fin (2 * g + 1), ∃ z : Spec (CommRingCat.of R) ⟶ C.Z (C.ptW F X).1, z ≫ C.ι (C.ptW F X).1 = C.sectionToProj (C.ptW F X).1 j :=
  C.lifts_of_iSup_eq_bot _ (C.iSup_sectionLiftIdeal_ptW_eq_bot F X)

theorem groupLaw_ptW {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t' (C.f (C.ptW F X).1)) :
    ((C.law (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X)).mul t' x y).1 ≫ (C.eX F X).hom =
      (X.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (RingHom.id R)))
        ⟨x.1 ≫ (C.eX F X).hom, by rw [Category.assoc, (C.isPullback_eX_hom F X).w, ← Category.assoc, x.2]⟩
        ⟨y.1 ≫ (C.eX F X).hom, by rw [Category.assoc, (C.isPullback_eX_hom F X).w, ← Category.assoc, y.2]⟩).1 := by
  refine GoodReductionJacobian.RelativeGroupLaw.mul_comp_eq_mul_of_isPullback_of_one_comp_eq (RingHom.id R) (C.eX F X).hom
    (C.isPullback_eX_hom F X) X.L _ (C.bundle (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X)) ?_ t' x y
  rw [(C.law_spec (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X)).1, specMap_id_eq, Category.id_comp]
  show (C.zsec (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) 0).1 ≫ _ = _
  rw [liftedSection_ptW_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold secX
  rw [dif_pos (Fin.val_zero _)]

theorem h₃_ptW :
    C.I₃ (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X) n = ⊥ := by
  rw [I₃_eq_bot_iff]
  intro i
  apply Subtype.ext
  rw [← cancel_mono (C.eX F X).hom]
  have hn := nsmul_comp_of_mul_comp (Spec.map (CommRingCat.ofHom (RingHom.id R))) (C.eX F X).hom
    (C.isPullback_eX_hom F X).w X.L (C.law (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X))
    (fun t' x y => C.groupLaw_ptW F X t' x y) (𝟙 _) n (C.FamilySection (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) i)
  have h1 := one_comp_of_mul_comp (Spec.map (CommRingCat.ofHom (RingHom.id R))) (C.eX F X).hom
    (C.isPullback_eX_hom F X).w X.L (C.law (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X))
    (fun t' x y => C.groupLaw_ptW F X t' x y) (𝟙 _)
  rw [hn, h1]
  have hid : 𝟙 (Spec (CommRingCat.of R)) ≫ Spec.map (CommRingCat.ofHom (RingHom.id R)) = 𝟙 _ := by
    rw [specMap_id_eq, Category.comp_id]
  have hP : (pushAlong (Spec.map (CommRingCat.ofHom (RingHom.id R))) (C.eX F X).hom (C.isPullback_eX_hom F X).w
      (C.FamilySection (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) i)).1 = (X.P i).1 := by
    rw [pushAlong_coe]
    show (C.zsec (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) ⟨i.1 + 1, by omega⟩).1 ≫ _ = _
    rw [liftedSection_ptW_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    unfold secX
    rw [dif_neg (Nat.succ_ne_zero _)]
    congr 2
  rw [nsmul_coe_congr X.L hid n _ (X.P i) hP, one_coe_congr X.L hid]
  exact congrArg Subtype.val (X.P_torsion i)

end PT2
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace HilbertEmbeddingData
variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf) {n : ℕ} (F : C.FramedPt n)

theorem ptW_mem {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R)
    (h₄ : C.U₄ (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X) n = Set.univ) : C.Mem n (C.ptW F X).1 :=
  ⟨C.iSup_sectionLiftIdeal_ptW_eq_bot F X, C.h₂_ptW F X, C.h₃_ptW F X, h₄⟩

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HNSol
namespace L4Aux

open AlgebraicGeometry

def castBase {R : Type} [CommRing R] {X : Scheme.{0}} {f f' : X ⟶ Spec (.of R)} (h : f = f')
    {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N) : M.ProjPresentation f' N := h ▸ 𝔓

theorem castBase_toProj {R : Type} [CommRing R] {X : Scheme.{0}} {f f' : X ⟶ Spec (.of R)} (h : f = f')
    {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N) : (castBase h 𝔓).toProj = 𝔓.toProj := by
  subst h; rfl

theorem castBase_σ {R : Type} [CommRing R] {X : Scheme.{0}} {f f' : X ⟶ Spec (.of R)} (h : f = f')
    {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N) (i : Fin (N + 1)) : (castBase h 𝔓).σ i = 𝔓.σ i := by
  subst h; rfl

theorem iso_inv_hom_apply {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    (e.inv.app U) ((e.hom.app U) x) = x := by
  change ((e.hom.app U) ≫ (e.inv.app U)) x = x
  rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
  rfl

theorem isSectionBasisOn_iff_of_iso {S : Type} [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    {M M' : X.Modules} (V : X.Opens) (φ : M ≅ M') (u : Γ(X, V)) (hu : IsUnit u) {m : ℕ}
    (s : Fin m → Γ(M, V)) (s' : Fin m → Γ(M', V)) (h : ∀ i, s' i = u • (φ.hom.app V) (s i)) :
    Scheme.Modules.IsSectionBasisOn f M V s ↔ Scheme.Modules.IsSectionBasisOn f M' V s' := by
  let ψ : Γ(M, V) → Γ(M', V) := fun x => u • (φ.hom.app V) x
  have hψ : Function.Bijective ψ := by
    obtain ⟨w, rfl⟩ := hu
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y => (φ.inv.app V) (((w⁻¹ : (Γ(X, V))ˣ) : Γ(X, V)) • y), ?_, ?_⟩
    · intro x
      change (φ.inv.app V) (((w⁻¹ : (Γ(X, V))ˣ) : Γ(X, V)) • ((w : Γ(X, V)) • (φ.hom.app V) x)) = x
      rw [smul_smul, Units.inv_mul, one_smul, iso_inv_hom_apply]
    · intro y
      change (w : Γ(X, V)) • (φ.hom.app V) ((φ.inv.app V) (((w⁻¹ : (Γ(X, V))ˣ) : Γ(X, V)) • y)) = y
      have : (φ.hom.app V) ((φ.inv.app V) (((w⁻¹ : (Γ(X, V))ˣ) : Γ(X, V)) • y)) =
          ((w⁻¹ : (Γ(X, V))ˣ) : Γ(X, V)) • y := by
        change ((φ.inv.app V) ≫ (φ.hom.app V)) _ = _
        rw [← Scheme.Modules.Hom.comp_app, φ.inv_hom_id, Scheme.Modules.Hom.id_app]
        rfl
      rw [this, smul_smul, Units.mul_inv, one_smul]
  have hcomp : (fun c : Fin m → S =>
      ∑ i, ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) • s' i) =
      ψ ∘ (fun c : Fin m → S => ∑ i, ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) • s i) := by
    funext c
    simp only [Function.comp_apply, ψ, map_sum, Finset.smul_sum, Scheme.Modules.Hom.app_smul, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  unfold Scheme.Modules.IsSectionBasisOn
  rw [hcomp]
  exact ⟨fun hb => hψ.comp hb, fun hb => (Function.Bijective.of_comp_iff' hψ _).mp hb⟩

end L4Aux
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

namespace HilbertEmbeddingData

variable {B : Type} [CommRing B] {N g : ℕ} {hf : ℕ → ℕ} (C : HilbertEmbeddingData B N g hf)

section
variable {n : ℕ} (F : C.FramedPt n) {R : Type} [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R)

theorem isSectionBasisOn_eX_inv :
    Scheme.Modules.IsSectionBasisOn X.f ((Scheme.Modules.pullback (C.eX F X).inv).obj (C.polMod (C.ptW F X).1))
      ((C.eX F X).inv ⁻¹ᵁ ⊤) (fun i => Scheme.Modules.pullbackLocalSection (C.eX F X).inv ((C.polPres (C.ptW F X).1).σ i)) := by
  classical
  obtain ⟨𝔓e, hσe, htoe⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq (C.eX F X).inv
      (C.polPres (C.ptW F X).1)
  have hbase : (C.eX F X).inv ≫ C.f (C.ptW F X).1 = X.f := by
    rw [← C.eX_f F X, Iso.inv_hom_id_assoc]
  have hto : X.frame.toProj = (L4Aux.castBase hbase 𝔓e).toProj := by
    rw [L4Aux.castBase_toProj, htoe, polPres_toProj, eX_inv_ι]
  obtain ⟨Ψ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.nonempty_iso_of_toProj_eq X.frame (L4Aux.castBase hbase 𝔓e) hto
  obtain ⟨𝔓t, htot, hσt⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_of_iso X.frame Ψ
  obtain ⟨u, hu⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_unit_smul_eq_of_toProj_eq 𝔓t
    (L4Aux.castBase hbase 𝔓e) (htot.trans hto)
  refine (L4Aux.isSectionBasisOn_iff_of_iso X.f ⊤ Ψ (u : Γ(X.A, ⊤)) u.isUnit X.frame.σ
    (fun i => Scheme.Modules.pullbackLocalSection (C.eX F X).inv ((C.polPres (C.ptW F X).1).σ i)) ?_).mp X.frame_basis
  intro i
  rw [← hσt i, ← hu i, L4Aux.castBase_σ, hσe i]
  rfl

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

theorem h₄_ptW {n : ℕ} (F : C.FramedPt n) {R : Type} [CommRing R] [Algebra B R] (hn : IsUnit ((n : ℕ) : R))
    (X : FramedPolarisedAbelianScheme g N n R) :
    C.U₄ (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X) n = Set.univ := by
  classical

  have hP' : ∀ i, (C.FamilySection (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) i).1 ≫ (C.eX F X).hom =
      Spec.map (CommRingCat.ofHom (RingHom.id R)) ≫ (X.P i).1 := by
    intro i
    rw [specMap_id_eq, Category.id_comp]
    show (C.zsec (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) ⟨i.1 + 1, by omega⟩).1 ≫ _ = _
    rw [liftedSection_ptW_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    unfold secX
    rw [dif_neg (Nat.succ_ne_zero _)]
    congr 2
  have hlev : C.U₄lev (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X) n = Set.univ := by
    have key := GoodReductionJacobian.RelativeGroupLaw.setOf_finComb_injective_and_forall_torsion_exists_baseChange_eq_preimage
      X.L X.comm X.bundle g X.dim_fibre n hn X.P (RingHom.id R)
      (C.law (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X)) (C.eX F X).hom (C.isPullback_eX_hom F X)
      (fun t' x y => C.groupLaw_ptW F X t' x y) (C.FamilySection (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X)) hP'
    have huniv : {s : ↥(Spec (CommRingCat.of R)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k),
        RingHom.ker sk = s.asIdeal →
        (∀ c c' : Fin (2 * g) → Fin n,
          X.L.finComb (Spec.map (CommRingCat.ofHom sk))
              (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (X.P i)) (fun i => (c i : ℕ)) =
            X.L.finComb (Spec.map (CommRingCat.ofHom sk))
              (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (X.P i)) (fun i => (c' i : ℕ)) →
          c = c') ∧
        (∀ Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) X.f,
          X.L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = X.L.one (Spec.map (CommRingCat.ofHom sk)) →
          ∃ c : Fin (2 * g) → Fin n,
            X.L.finComb (Spec.map (CommRingCat.ofHom sk))
              (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (X.P i)) (fun i => (c i : ℕ)) = Q)} =
        Set.univ :=
      Set.eq_univ_iff_forall.mpr fun t k _ _ sk _ => ⟨X.P_indep k sk, X.P_span k sk⟩
    show {t | _} = Set.univ
    rw [key, huniv, Set.preimage_univ]

  have hlin : C.U₄lin (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X) = Set.univ := by
    have h := ((C.U₄lin_spec (C.ptW F X).1 (C.exists_lift_sectionToProj_ptW F X) (C.h₂_ptW F X)).2 R (RingHom.id R) X.A X.f (C.eX F X).inv
      (C.isPullback_eX_inv F X)).mp (C.isSectionBasisOn_eX_inv F X)
    refine Set.eq_univ_of_univ_subset (fun t _ => h ⟨t, ?_⟩)
    ext; rfl
  show C.U₄lev _ _ _ n ∩ C.U₄lin _ _ _ = Set.univ
  rw [hlev, hlin, Set.univ_inter]

end HilbertEmbeddingData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"
end HNSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol"

open HNSol in
theorem solution
    (g N n : ℕ) (B : Type) [CommRing B] [IsNoetherianRing B] (hn : IsUnit ((n : ℕ) : B)) :
    ∃ (H : Scheme.{0}) (M : ℕ)
      (j : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) B))
      (_ : IsImmersion j) (_ : LocallyOfFiniteType j) (_ : QuasiCompact j)
      (pt : ∀ (R : Type) [CommRing R] [Algebra B R],
        FramedPolarisedAbelianScheme g N n R →
          {h : Spec (CommRingCat.of R) ⟶ H // h ≫ j ≫ ProjSpace.π B M = Spec.map (CommRingCat.ofHom (algebraMap B R))}),
      (∀ (R : Type) [CommRing R] [Algebra B R] (h : Spec (CommRingCat.of R) ⟶ H)
          (_ : h ≫ j ≫ ProjSpace.π B M = Spec.map (CommRingCat.ofHom (algebraMap B R))),
          ∃ X : FramedPolarisedAbelianScheme g N n R, (pt R X).1 = h) ∧
      (∀ (R : Type) [CommRing R] [Algebra B R] (X X' : FramedPolarisedAbelianScheme g N n R),
          (pt R X).1 = (pt R X').1 ↔
            ∃ (e₀ : X.A ≅ X'.A), e₀.hom ≫ X'.f = X.f ∧ e₀.hom ≫ X'.frame.toProj = X.frame.toProj ∧
              (X.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X.frame.toProj =
                (X'.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X'.frame.toProj ∧
              ∀ i, (X.P i).1 ≫ X.frame.toProj = (X'.P i).1 ≫ X'.frame.toProj) ∧
      (∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R'] (φ : R →ₐ[B] R')
          (X : FramedPolarisedAbelianScheme g N n R) (X' : FramedPolarisedAbelianScheme g N n R'),
          FramedPolarisedAbelianScheme.IsPullback φ.toRingHom X X' →
            (pt R' X').1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt R X).1) := by
  classical
  by_cases hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (d : ℚ)
  swap
  · exact HNSol.holeE g N n B hP
  obtain ⟨D₀, hHilb⟩ := AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_isProper_locallyOfFinitePresentation_hilbertFunctionOf N (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g) hP
  obtain ⟨D₁, hΦ⟩ := AlgebraicGeometry.HilbertFunctor.exists_closedImmersion_flat_lfp_forall_mem_iff_of_point_hilbertFunctionOf N (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g) hP
  obtain ⟨D₃, hFH⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_point_forall_mem_iff_frame_toProj g N n hP
  let m : ℕ := max (max D₀ D₁) D₃
  obtain ⟨Hilb, p, ptH, hptmap, hptnat, hptp, hproperH, hlfpH, hAFH, N', ιH, hιH, hιHp⟩ :=
    hHilb m (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Φ, hΦ1, hΦ2, hΦ3, hΦ4, hΦ5⟩ := hΦ m (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨W₀, πW, M, jW, hjW, hjWπ, prH, prY, projection_comp_proj, hW⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_proj_forall_bijective_pullback_points Hilb p N' ιH hιH hιHp B N (2 * g + 1)

  let C : HNSol.HilbertEmbeddingData B N g (hilbertFunctionOf N (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g) m) :=
    { Hilb := Hilb, ptH := ptH, ptH_nat := hptnat, ptH_map := hptmap, Φ := Φ, Φ_closed := hΦ1, Φ_inj := hΦ2, Map_baseChange₃ := @hΦ3,
      W₀ := W₀, πW := πW, M := M, jW := jW, embedding_isClosedImmersion := hjW, embedding_comp_proj := hjWπ, prH := prH, prY := prY, projection_comp_proj := projection_comp_proj, hW := @hW }
  have hLiftUniqueness := fun (A : Type) [CommRing A] (Z Z' : Scheme.{0})
      (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
      (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
      (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι') =>
    @AlgebraicGeometry.ProjSpace.exists_iso_comp_eq_of_isClosedImmersion_of_forall_app_awayToSection_eq_zero_iff A _ N m Z Z' ι ι' hι hι'
  let F : C.FramedPt n := C.framedPt (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g) m n (hFH m (le_max_right _ _)) hΦ5 hLiftUniqueness
  obtain ⟨H, C₂, V₁, C₁, j₄, j₃, j₂, j₁, ho₄, hc₃, ho₂, hc₁, hchain⟩ := C.exists_chain n hn
  haveI := ho₄; haveI := hc₃; haveI := ho₂; haveI := hc₁; haveI := hjW
  obtain ⟨hImm, hLFT, hQC⟩ := HNSol.isImmersion_locallyOfFiniteType_quasiCompact_comp (B := B) j₄ j₃ j₂ j₁ jW

  have hnR : ∀ (R : Type) [CommRing R] [Algebra B R], IsUnit ((n : ℕ) : R) := fun R _ _ => by
    simpa only [map_natCast] using hn.map (algebraMap B R)

  haveI hmono : Mono (j₄ ≫ j₃ ≫ j₂ ≫ j₁) := by infer_instance

  have hpt : ∀ (R : Type) [CommRing R] [Algebra B R] (X : FramedPolarisedAbelianScheme g N n R),
      ∃ h : Spec (CommRingCat.of R) ⟶ H, h ≫ j₄ ≫ j₃ ≫ j₂ ≫ j₁ = (C.ptW F X).1 :=
    fun R _ _ X => (hchain R (C.ptW F X).1).mpr (C.ptW_mem F X (C.h₄_ptW F (hnR R) X))
  refine ⟨H, M, j₄ ≫ j₃ ≫ j₂ ≫ j₁ ≫ jW, hImm, hLFT, hQC,
    fun R _ _ X => ⟨(hpt R X).choose, ?_⟩, ?_, ?_, ?_⟩
  ·
    have hc := (hpt R X).choose_spec
    have e1 : (hpt R X).choose ≫ (j₄ ≫ j₃ ≫ j₂ ≫ j₁ ≫ jW) ≫ ProjSpace.π B M =
        ((hpt R X).choose ≫ j₄ ≫ j₃ ≫ j₂ ≫ j₁) ≫ jW ≫ ProjSpace.π B M := by simp only [Category.assoc]
    rw [e1, hc, hjWπ]
    exact (C.ptW F X).2
  ·
    intro R _ _ h hh
    let s : {s : Spec (CommRingCat.of R) ⟶ C.W₀ // s ≫ C.πW = Spec.map (CommRingCat.ofHom (algebraMap B R))} :=
      ⟨h ≫ j₄ ≫ j₃ ≫ j₂ ≫ j₁, by show h ≫ j₄ ≫ j₃ ≫ j₂ ≫ j₁ ≫ πW = _; rw [← hjWπ]; simpa only [Category.assoc] using hh⟩
    have hs : C.Mem n s.1 := (hchain R s.1).mp ⟨h, rfl⟩
    refine ⟨C.framedOf s.1 (hnR R) hs (fun {X} f M {m} σ h => AlgebraicGeometry.Scheme.Modules.isSectionBasis_of_isSectionBasisOn_pullback_id f M σ h), ?_⟩
    show (hpt R _).choose = h
    apply hmono.right_cancellation
    rw [(hpt R _).choose_spec, C.ptW_framedOf F s (hnR R) hs]
  ·
    intro R _ _ X X'
    rw [← C.ptW_eq_iff_embedded F X X']
    constructor
    · intro h
      have h' : (hpt R X).choose = (hpt R X').choose := h
      rw [← (hpt R X).choose_spec, ← (hpt R X').choose_spec, h']
    · intro h
      show (hpt R X).choose = (hpt R X').choose
      apply hmono.right_cancellation
      rw [(hpt R X).choose_spec, (hpt R X').choose_spec, h]
  ·
    intro R R' _ _ _ _ φ X X' hPB
    show (hpt R' X').choose = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (hpt R X).choose
    apply hmono.right_cancellation
    rw [(hpt R' X').choose_spec, Category.assoc, (hpt R X).choose_spec]
    exact C.ptW_naturality F φ X X' hPB
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj
attribute [-instance] AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.isClosedImmersion_adicThickeningι AlgebraicGeometry.SquareZero.isLocalRing' AlgebraicGeometry.SquareZero.isLocalRing instTopologicallyFGOfFiniteType AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase
attribute [-instance] AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter
attribute [-instance] AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup
attribute [-instance] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instAddCommGroup GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instDistribMulAction
attribute [-instance] GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instInhabited GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId TateModule.instModule TateModule.instSMul GaloisRepAdic.instAddCommGroup GaloisRepAdic.instFree GaloisRepAdic.instFinite GaloisRepAdic.instModule ResidualGaloisRep.instModule ResidualGaloisRep.instModuleFinite ResidualGaloisRep.instAddCommGroup WeierstrassCurve.Affine.Point.instFinite int_three_isPrime int_bot_isPrime CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite PDivisibleGroup.instHopfAlgebra PDivisibleGroup.instModuleFinite PDivisibleGroup.instCommRing PDivisibleGroup.instIsCocomm PDivisibleGroup.instModuleFree PDivisibleGroup.instModuleFlat MvFormalGroup.instIsCommAddMv
attribute [-instance] CerednikDrinfeld.BruhatTits.instGraphActionGLTree CerednikDrinfeld.BruhatTits.instMulActionGLVertex CerednikDrinfeld.BruhatTits.instGraphActionPGLTree CerednikDrinfeld.BruhatTits.instMulActionPGLVertex CerednikDrinfeld.Mumford.dartAction CerednikDrinfeld.FormalODModule.isComm MvFormalGroup.Hom.instNeg MvFormalGroup.End.instAddCommGroup MvFormalGroup.Hom.instAddCommGroup MvFormalGroup.End.instRing MvFormalGroup.End.instMonoid MvFormalGroup.End.instSemiring MvFormalGroup.End.instAddCommMonoid MvFormalGroup.Hom.instZero MvFormalGroup.Hom.instAdd MvFormalGroup.Hom.instAddCommMonoid
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj
attribute [-simp] PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd
attribute [-simp] AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app
attribute [-simp] AlgebraicGeometry.adicThickeningTransition_ι AlgebraicGeometry.SmallExtension.pairFst_apply AlgebraicGeometry.SmallExtension.pairSnd_apply AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul AlgebraicGeometry.TangentPoints.map_coe AlgebraicGeometry.SquareZero.basePoint_toBase_assoc AlgebraicGeometry.SquareZero.basePoint_toBase AlgebraicGeometry.SquareZero.basePoint_specMap AlgebraicGeometry.SquareZero.basePointOver_coe AlgebraicGeometry.SquareZero.specMap_toBase_assoc AlgebraicGeometry.SquareZero.specMapOver_coe AlgebraicGeometry.RelPicard.TrivialModDeformations.map_coe AlgebraicGeometry.SquareZero.specMap_toBase AlgebraicGeometry.SquareZero.basePoint_specMap_assoc AlgebraicGeometry.RelTangentPoints.const_coe AlgebraicGeometry.SquareZero.zeroSection_fst AlgebraicGeometry.SquareZero.zeroSection_snd_assoc AlgebraicGeometry.SquareZero.zeroSection_fst_assoc AlgebraicGeometry.TangentPoints.zero_coe AlgebraicGeometry.SquareZero.zeroSection_snd AlgebraicGeometry.RelTangentPoints.translate_coe Algebra.PointDerivations.map_apply_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add
attribute [-simp] AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.mapOnProd_snd_assoc PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk
attribute [-simp] AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply
attribute [-simp] ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single
attribute [-simp] ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def
attribute [-simp] AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.RiemannForm.ofUnitPt_toUnitPt AlgebraicGeometry.RiemannForm.toUnitPt_coe AlgebraicGeometry.RiemannForm.toUnitPt_ofUnitPt AlgebraicGeometry.RiemannForm.ofUnitPt_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ofPoint_toPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_map_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_symm_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_ofPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_symm_apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.mapPoint_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_smul_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero TateModule.smul_apply TateModule.coe_mulP TateModule.proj_apply TateModule.coe_add TateModule.coe_sub WeierstrassCurve.tateModuleRepOfBasis_V TateModule.coe_zero TateModule.rep_apply WeierstrassCurve.tateModuleRep_V WeierstrassCurve.tateModuleRepOfBasis_ρ_apply GaloisRep.padicIntToRingLevel_apply TateModule.coe_neg WeierstrassCurve.tateModuleRep_ρ_apply
attribute [-simp] GaloisRepAdic.mk.injEq GaloisRepAdic.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.injEq ResidualGaloisRep.mk.sizeOf_spec ResidualGaloisRep.mk.injEq ResidualGaloisRep.Equiv.mk.sizeOf_spec ResidualGaloisRep.Equiv.mk.injEq CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero
attribute [-simp] ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply GoodReductionJacobian.RelativeGroupLaw.eigenInclusion_app GoodReductionJacobian.RelativeGroupLaw.eigenSubpresheaf_obj PDivisibleGroup.counit_transition PDivisibleGroup.Hopf.nsmulAlgHom_one PDivisibleGroup.Hopf.torsionIdeal_zero PDivisibleGroup.Hopf.nsmulAlgHom_zero_apply PDivisibleGroup.Hopf.torsionIdeal_one PDivisibleGroup.Hopf.counit_nsmulAlgHom PDivisibleGroup.mk.sizeOf_spec PDivisibleGroup.mk.injEq PDivisibleGroup.height_eq MvFormalGroup.mk.injEq MvFormalGroup.nthSeries_zero MvFormalGroup.Hom.mk.sizeOf_spec MvFormalGroup.Hom.mk.injEq
attribute [-simp] MvFormalGroup.mk.sizeOf_spec AlgebraicGeometry.Scheme.nilpPoints_map_val LT.LatticeTree.IntegralAut.refl_toField LT.LatticeTree.vecPair_one LT.LatticeTree.IntegralAut.mk.sizeOf_spec LT.LatticeTree.galVec_refl LT.LatticeTree.mulVecPair_zero LT.LatticeTree.galVec_apply LT.LatticeTree.vecPair_zero LT.LatticeTree.IntegralAut.refl_toBase LT.LatticeTree.scalarGL_coe LT.LatticeTree.IntegralAut.mk.injEq LT.LatticeTree.IntegralAut.comp_toBase_apply LT.LatticeTree.IntegralAut.unitMap_coe LT.LatticeTree.latticeGal_refl LT.LatticeTree.gammaZero_coe LT.LatticeTree.Vertex.act_mk LT.LatticeTree.Vertex.galAct_mk LT.LatticeTree.twoAdicTransvection_coe LT.LatticeTree.mulVecPair_one LT.LatticeTree.diagSnd_coe LT.LatticeTree.unitOfNeZero_coe LT.LatticeTree.IntegralAut.comp_toField_apply LT.LatticeTree.mulVecLinR_apply CerednikDrinfeld.BruhatTits.vertPermHom_apply CerednikDrinfeld.BruhatTits.gl_smul_mk CerednikDrinfeld.BruhatTits.projGenLinGroup_mk_smul_vertex CerednikDrinfeld.SpecialFormal.Rigidified.mk.injEq CerednikDrinfeld.FormalODModule.actRingHom_apply CerednikDrinfeld.SpecialFormalODModule.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.Hom.mk.injEq CerednikDrinfeld.FormalODModule.map_id CerednikDrinfeld.SpecialFormal.Series.map_id CerednikDrinfeld.SpecialFormal.Rigidified.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.twist_obj CerednikDrinfeld.SpecialFormalODModule.mk.injEq CerednikDrinfeld.FormalODModule.map_varpi CerednikDrinfeld.FormalODModule.map_act CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.injEq CerednikDrinfeld.FormalODModule.mk.injEq
attribute [-simp] CerednikDrinfeld.FormalODModule.Hom.mk.sizeOf_spec CerednikDrinfeld.SpecialFormal.ModuliPackage.mk.sizeOf_spec CerednikDrinfeld.FormalODModule.map_F CerednikDrinfeld.SpecialFormal.Rigidified.map_n CerednikDrinfeld.SpecialFormal.Rigidified.map_ρ CerednikDrinfeld.SpecialFormal.IsLawHom.toHom_toPowerSeries CerednikDrinfeld.SpecialFormal.Series.map_ringHom_id CerednikDrinfeld.FormalODModule.actEnd_toPowerSeries CerednikDrinfeld.SpecialFormal.Rigidified.map_X CerednikDrinfeld.FormalODModule.varpiEnd_toPowerSeries CerednikDrinfeld.FormalODModule.mk.sizeOf_spec MvFormalGroup.Hom.toPowerSeries_sub MvFormalGroup.linearPartHom_intCast MvFormalGroup.constantCoeff_negSeries MvFormalGroup.toPowerSeries_invHom MvFormalGroup.linearPartHom_neg MvFormalGroup.End.toPowerSeries_sub MvFormalGroup.End.toPowerSeries_neg MvFormalGroup.constantCoeff_invSeries MvFormalGroup.negApprox_zero MvFormalGroup.Hom.toPowerSeries_neg MvFormalGroup.Hom.toPowerSeries_neg' MvFormalGroup.linearPartHom_apply MvFormalGroup.linearPart_zero MvFormalGroup.linearPart_X MvFormalGroup.End.toPowerSeries_mul MvFormalGroup.Hom.toPowerSeries_add MvFormalGroup.End.toPowerSeries_add MvFormalGroup.End.toPowerSeries_one MvFormalGroup.End.toPowerSeries_zero MvFormalGroup.Hom.toPowerSeries_zero MvFormalGroup.linearPartHom_natCast MvFormalGroup.Hom.toPowerSeries_zero' MvFormalGroup.End.toPowerSeries_natCast GoodReductionJacobian.BareDeformation.mk.sizeOf_spec GoodReductionJacobian.BareDeformation.mk.injEq

set_option autoImplicit false

open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isImmersion_proj_represents_embedded_of_isNoetherianRing
    (g N n : ℕ) (B : Type) [CommRing B] [IsNoetherianRing B] (hn : IsUnit ((n : ℕ) : B)) :
    ∃ (H : Scheme.{0}) (M : ℕ)
      (j : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) B))
      (_ : IsImmersion j) (_ : LocallyOfFiniteType j) (_ : QuasiCompact j)
      (pt : ∀ (R : Type) [CommRing R] [Algebra B R],
        FramedPolarisedAbelianScheme g N n R →
          {h : Spec (CommRingCat.of R) ⟶ H // h ≫ j ≫ ProjSpace.π B M = Spec.map (CommRingCat.ofHom (algebraMap B R))}),
      (∀ (R : Type) [CommRing R] [Algebra B R] (h : Spec (CommRingCat.of R) ⟶ H)
          (_ : h ≫ j ≫ ProjSpace.π B M = Spec.map (CommRingCat.ofHom (algebraMap B R))),
          ∃ X : FramedPolarisedAbelianScheme g N n R, (pt R X).1 = h) ∧
      (∀ (R : Type) [CommRing R] [Algebra B R] (X X' : FramedPolarisedAbelianScheme g N n R),
          (pt R X).1 = (pt R X').1 ↔
            ∃ (e₀ : X.A ≅ X'.A), e₀.hom ≫ X'.f = X.f ∧ e₀.hom ≫ X'.frame.toProj = X.frame.toProj ∧
              (X.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X.frame.toProj =
                (X'.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X'.frame.toProj ∧
              ∀ i, (X.P i).1 ≫ X.frame.toProj = (X'.P i).1 ≫ X'.frame.toProj) ∧
      (∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R'] (φ : R →ₐ[B] R')
          (X : FramedPolarisedAbelianScheme g N n R) (X' : FramedPolarisedAbelianScheme g N n R'),
          FramedPolarisedAbelianScheme.IsPullback φ.toRingHom X X' →
            (pt R' X').1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt R X).1) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.solution
end
