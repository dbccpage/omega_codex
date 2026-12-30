import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.ForMathlib.Compatibility.ShortNames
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
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.Representability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.UniformCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.GeometricFibreHilbertFunction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.ContainmentLocusClosedFactors
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.CoproductOverHilbertPolynomials
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.HilbertPolynomialPieces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.LocalIsomorphismInvariance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Flatness.FibrewiseIsomorphismLocusOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Flatness.FibrewiseIsomorphismLocusQuasiCompact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.FlatClosedSubschemeGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.IsomorphismLocusFibres
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_closedImmersion_flat_lfp_forall_mem_iff_ker_ideal_eq_of_point_hilbertFunctionOf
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
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_closedImmersion_flat_lfp_forall_mem_iff_ker_ideal_eq_of_point_hilbertFunctionOf.HilbertPointClosedSubscheme"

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
                      den_mem := ⟨d, rfl⟩ })) = 0)) ∧

        (∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m)) (i : Fin (n + 1)),
          (Scheme.Hom.ker (Φ A p).2).ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
            Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) (ProjSpace.X_mem_one A n i) one_pos⟩ =
          Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
            F ∈ p.I ∧
            s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }) }) := by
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
  refine ⟨fun A _ p => Phi n _ A p, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  ·
    intro A _ p i
    dsimp only [Phi]
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact sheafOf_spec n A p.I i
end
end S_AlgebraicGeometry_HilbertFunctor_exists_closedImmersion_flat_lfp_forall_mem_iff_ker_ideal_eq_of_point_hilbertFunctionOf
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

theorem AlgebraicGeometry.HilbertFunctor.exists_closedImmersion_flat_lfp_forall_mem_iff_ker_ideal_eq_of_point_hilbertFunctionOf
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
                      den_mem := ⟨d, rfl⟩ })) = 0)) ∧

        (∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m)) (i : Fin (n + 1)),
          (Scheme.Hom.ker (Φ A p).2).ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
            Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) (ProjSpace.X_mem_one A n i) one_pos⟩ =
          Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
            F ∈ p.I ∧
            s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }) }) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_closedImmersion_flat_lfp_forall_mem_iff_ker_ideal_eq_of_point_hilbertFunctionOf.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_ideal_fg_forall_ker_ideal_basicOpen_eq_span_of_isClosedImmersion

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

namespace IdealFGAux

theorem exists_finite_subset_le_span {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) (hN : N.FG) (s : Set M) (h : N ≤ Submodule.span R s) :
    ∃ T : Set M, T ⊆ s ∧ T.Finite ∧ N ≤ Submodule.span R T := by
  classical
  obtain ⟨gens, rfl⟩ := hN
  have hg : ∀ g : ↥gens, ∃ T : Finset M, ↑T ⊆ s ∧ (g : M) ∈ Submodule.span R (T : Set M) := fun g =>
    Submodule.mem_span_finite_of_mem_span (h (Submodule.subset_span g.2))
  choose T hTS hgT using hg
  refine ⟨⋃ g : ↥gens, (T g : Set M), Set.iUnion_subset hTS, Set.finite_iUnion fun g => (T g).finite_toSet, ?_⟩
  rw [Submodule.span_le]
  intro g hg'
  exact Submodule.span_mono (Set.subset_iUnion (fun g : ↥gens => (T g : Set M)) ⟨g, hg'⟩) (hgT ⟨g, hg'⟩)

theorem exists_finite_subset_image {α β : Type*} (f : α → β) (s : Set α) (T : Set β) (hT : T.Finite)
    (h : T ⊆ f '' s) : ∃ P : Set α, P ⊆ s ∧ P.Finite ∧ T ⊆ f '' P := by
  classical
  have hc : ∀ t : ↥T, ∃ a ∈ s, f a = t := fun t => h t.2
  choose g hgS hgf using hc
  haveI := hT.to_subtype
  exact ⟨Set.range g, Set.range_subset_iff.mpr hgS, Set.finite_range g,
    fun t ht => ⟨g ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, hgf ⟨t, ht⟩⟩⟩

theorem homogeneousComponent_mul_left {σ : Type} {R : Type} [CommRing R] [DecidableEq σ]
    {p : MvPolynomial σ R} {k : ℕ} (hp : p.IsHomogeneous k) (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if k ≤ m then p * homogeneousComponent (m - k) q else 0 := by
  classical
  ext μ
  rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent]
  have hpdeg : ∀ α : σ →₀ ℕ, coeff α p ≠ 0 → Finsupp.degree α = k := fun α hα => by
    by_contra h
    exact hα (hp.coeff_eq_zero h)
  split_ifs with hμ hk
  · rw [CompatibilityTheory.MvPolynomial.coeff_mul, CompatibilityTheory.MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent]
    by_cases hα : coeff x.1 p = 0
    · rw [hα, zero_mul, zero_mul]
    · have h1 := hpdeg x.1 hα
      have h2 : Finsupp.degree x.2 = m - k := by
        have := congrArg Finsupp.degree hx
        rw [map_add, h1, hμ] at this
        omega
      rw [if_pos h2]
  · rw [CompatibilityTheory.MvPolynomial.coeff_zero, CompatibilityTheory.MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hα : coeff x.1 p = 0
    · rw [hα, zero_mul]
    · exfalso
      have h1 := hpdeg x.1 hα
      have := congrArg Finsupp.degree hx
      rw [map_add, h1, hμ] at this
      omega
  · rw [CompatibilityTheory.MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h2
    · by_cases hα : coeff x.1 p = 0
      · rw [hα, zero_mul]
      · exfalso
        have h1 := hpdeg x.1 hα
        have := congrArg Finsupp.degree hx
        rw [map_add, h1, h2] at this
        omega
    · rw [mul_zero]
  · rw [CompatibilityTheory.MvPolynomial.coeff_zero]

theorem homogeneousComponent_mem_span {σ : Type} {R : Type} [CommRing R] (s : Set (MvPolynomial σ R))
    (hs : ∀ F ∈ s, ∃ d : ℕ, F.IsHomogeneous d) (p : MvPolynomial σ R) (hp : p ∈ Ideal.span s) (d : ℕ) :
    homogeneousComponent d p ∈ Ideal.span s := by
  classical
  induction hp using Submodule.span_induction generalizing d with
  | mem x hx =>
    obtain ⟨e, he⟩ := hs x hx
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule e x).mpr he)]
    split_ifs
    · exact Ideal.subset_span hx
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d)
  | smul a x _ hx =>

    rw [smul_eq_mul, ← sum_homogeneousComponent a, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [homogeneousComponent_mul_left (homogeneousComponent_isHomogeneous k a)]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx (d - k))
    · exact Submodule.zero_mem _

theorem ker_ideal_fg_of_finitePresentation_app {Z Y : Scheme.{0}} (ι : Z ⟶ Y) [IsClosedImmersion ι]
    (U : Y.affineOpens) (h : (ι.app U.1).hom.FinitePresentation) : (ι.ker.ideal U).FG := by
  rw [Scheme.Hom.ker_apply]
  have h2 : Function.Surjective (ι.app U.1).hom := ι.app_surjective U.1 U.2
  letI alg : Algebra Γ(Y, U.1) Γ(Z, ι ⁻¹ᵁ U.1) := (ι.app U.1).hom.toAlgebra
  haveI : Algebra.FinitePresentation Γ(Y, U.1) Γ(Z, ι ⁻¹ᵁ U.1) := h
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId Γ(Y, U.1) Γ(Z, ι ⁻¹ᵁ U.1)) h2

theorem finitePresentation_app_of_comp {Z Y B : Scheme.{0}} (ι : Z ⟶ Y) (π : Y ⟶ B) [IsAffine B]
    [IsClosedImmersion ι] [LocallyOfFiniteType π] [LocallyOfFinitePresentation (ι ≫ π)]
    (U : Y.affineOpens) : (ι.app U.1).hom.FinitePresentation := by
  have hV : IsAffineOpen (ι ⁻¹ᵁ U.1) := U.2.preimage ι
  have e1 : ι ⁻¹ᵁ U.1 ≤ (ι ≫ π) ⁻¹ᵁ (⊤ : B.Opens) := le_top
  have h1 : ((ι ≫ π).appLE ⊤ (ι ⁻¹ᵁ U.1) e1).hom.FinitePresentation :=
    HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) _ inferInstance ⟨⊤, isAffineOpen_top B⟩ ⟨_, hV⟩ e1
  have h3 : (π.appLE ⊤ U.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) _ inferInstance ⟨⊤, isAffineOpen_top B⟩ U le_top
  have h2 : (ι ≫ π).appLE ⊤ (ι ⁻¹ᵁ U.1) e1 = π.appLE ⊤ U.1 le_top ≫ ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl := by
    rw [Scheme.Hom.appLE_comp_appLE]
  rw [h2, CommRingCat.hom_comp] at h1
  have h4 := RingHom.FinitePresentation.of_comp_finiteType _ h1 h3
  rwa [Scheme.Hom.appLE_eq_app] at h4

end IdealFGAux

open IdealFGAux in
theorem solution
    (A : Type) [CommRing A] (n : ℕ) (Z : Scheme.{0})
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    [IsClosedImmersion ι] [LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n)] :
    ∃ I₀ : Ideal (MvPolynomial (Fin (n + 1)) A), I₀.FG ∧
      (∀ p ∈ I₀, ∀ d : ℕ, homogeneousComponent d p ∈ I₀) ∧
      ∀ i : Fin (n + 1),
        ι.ker.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
            Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) (ProjSpace.X_mem_one A n i) one_pos⟩ =
          Ideal.span {a | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d), F ∈ I₀ ∧
            a = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })} := by
  classical

  haveI hπ : LocallyOfFiniteType (ProjSpace.π A n) := by
    have h1 : LocallyOfFiniteType (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) :=
      inferInstance
    have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (ProjSpace.grad0Equiv A n).toRingHom)) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom]
      exact RingHom.FiniteType.of_surjective _ (ProjSpace.grad0Equiv A n).surjective
    show LocallyOfFiniteType (Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (ProjSpace.grad0Equiv A n).toRingHom))
    exact MorphismProperty.comp_mem _ _ _ h1 h2

  let U : Fin (n + 1) → (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).affineOpens := fun i =>
    ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
      Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) (ProjSpace.X_mem_one A n i) one_pos⟩
  let Sig : Type := Σ d : ℕ, {F : MvPolynomial (Fin (n + 1)) A // F.IsHomogeneous d}
  let sec : ∀ i : Fin (n + 1), Sig →
      Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A), Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i)) :=
    fun i x => (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
      (HomogeneousLocalization.mk
        { deg := x.1
          num := ⟨x.2.1, (MvPolynomial.mem_homogeneousSubmodule x.1 x.2.1).mpr x.2.2⟩
          den := ⟨X i ^ x.1, (MvPolynomial.mem_homogeneousSubmodule x.1 _).mpr (MvPolynomial.isHomogeneous_X_pow i x.1)⟩
          den_mem := ⟨x.1, rfl⟩ })

  have hset : ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (i : Fin (n + 1)),
      { a | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d), F ∈ I ∧
            a = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }) } = sec i '' {x : Sig | x.2.1 ∈ I} := by
    intro I i
    ext a
    constructor
    · rintro ⟨d, F, hF, hFI, rfl⟩
      exact ⟨⟨d, ⟨F, hF⟩⟩, hFI, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, x.2.1, x.2.2, hx, rfl⟩

  let IV : Ideal (MvPolynomial (Fin (n + 1)) A) := Ideal.span
    { F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d), 0 ≤ d ∧
      ∀ i : Fin (n + 1),
      ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
        ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
          (HomogeneousLocalization.mk
            { deg := d
              num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
              den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
              den_mem := ⟨d, rfl⟩ })) = 0 }
  obtain ⟨𝓘, h𝓘⟩ := AlgebraicGeometry.ProjSpace.exists_idealSheafData_ideal_basicOpen_eq_span n A IV
  have hK : 𝓘 = ι.ker :=
    AlgebraicGeometry.ProjSpace.eq_ker_of_ideal_basicOpen_eq_span_of_isClosedImmersion n A Z ι inferInstance 0 𝓘 h𝓘
  have hker : ∀ i : Fin (n + 1), ι.ker.ideal (U i) = Ideal.span (sec i '' {x : Sig | x.2.1 ∈ IV}) := by
    intro i
    rw [← hK, ← hset IV i]
    exact h𝓘 i

  have hfin : ∀ i : Fin (n + 1), ∃ P : Set Sig, P ⊆ {x : Sig | x.2.1 ∈ IV} ∧ P.Finite ∧
      ι.ker.ideal (U i) ≤ Ideal.span (sec i '' P) := by
    intro i
    have hfg : (ι.ker.ideal (U i)).FG :=
      ker_ideal_fg_of_finitePresentation_app ι (U i) (finitePresentation_app_of_comp ι (ProjSpace.π A n) (U i))
    obtain ⟨T, hTS, hTfin, hle⟩ := exists_finite_subset_le_span _ hfg _ (le_of_eq (hker i))
    obtain ⟨P, hPS, hPfin, hTP⟩ := exists_finite_subset_image (sec i) _ T hTfin hTS
    exact ⟨P, hPS, hPfin, hle.trans (Submodule.span_mono hTP)⟩
  choose P hPsub hPfin hPle using hfin

  let I₀ : Ideal (MvPolynomial (Fin (n + 1)) A) := Ideal.span ((fun x : Sig => x.2.1) '' ⋃ i, P i)
  have hI₀IV : I₀ ≤ IV := by
    rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hPsub i hi
  refine ⟨I₀, ?_, ?_, ?_⟩
  ·
    exact Submodule.fg_span ((Set.finite_iUnion hPfin).image _)
  ·
    intro p hp d
    refine homogeneousComponent_mem_span _ ?_ p hp d
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x.1, x.2.2⟩
  ·
    intro i
    apply le_antisymm
    · refine (hPle i).trans (Ideal.span_mono ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.1, x.2.1, x.2.2, Ideal.subset_span ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro a ⟨d, F, hF, hFI, rfl⟩
      show _ ∈ ι.ker.ideal (U i)
      rw [hker i]
      exact Ideal.subset_span ⟨⟨d, ⟨F, hF⟩⟩, hI₀IV hFI, rfl⟩
end S_AlgebraicGeometry_ProjSpace_exists_ideal_fg_forall_ker_ideal_basicOpen_eq_span_of_isClosedImmersion
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_ideal_fg_forall_ker_ideal_basicOpen_eq_span_of_isClosedImmersion
    (A : Type) [CommRing A] (n : ℕ) (Z : Scheme.{0})
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    [IsClosedImmersion ι] [LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n)] :
    ∃ I₀ : Ideal (MvPolynomial (Fin (n + 1)) A), I₀.FG ∧
      (∀ p ∈ I₀, ∀ d : ℕ, homogeneousComponent d p ∈ I₀) ∧
      ∀ i : Fin (n + 1),
        ι.ker.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
            Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) (ProjSpace.X_mem_one A n i) one_pos⟩ =
          Ideal.span {a | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d), F ∈ I₀ ∧
            a = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_ideal_fg_forall_ker_ideal_basicOpen_eq_span_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPolynomial_eq_of_closedImmersionBySections
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec
attribute [-simp] DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra GoodReductionJacobian
p2m_open "CategoryTheory.MonoidalCategory"
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HilbP

abbrev PPn (A : Type) [CommRing A] (n : ℕ) : Scheme.{0} := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)

section Emb

variable {S : Type} [CommRing S] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {𝓛X : X.Modules} {n : ℕ}
  (𝔓 : Scheme.Modules.ProjPresentation 𝓛X f n) (S' : Type) [CommRing S']
  (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (ψ : S →+* S') (hs : s = Spec.map (CommRingCat.ofHom ψ))

include hs in
theorem comm_emb :
    letI : Algebra S S' := ψ.toAlgebra
    (pullback.fst f s ≫ 𝔓.toProj) ≫ ProjSpace.π S n =
      pullback.snd f s ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) := by
  rw [Category.assoc, 𝔓.toProj_π, pullback.condition, hs]

def emb : pullback f s ⟶ PPn S' n :=
  letI : Algebra S S' := ψ.toAlgebra
  (ProjSpace.isPullback_map S S' n).lift (pullback.fst f s ≫ 𝔓.toProj) (pullback.snd f s) (comm_emb 𝔓 S' s ψ hs)

theorem emb_π : emb 𝔓 S' s ψ hs ≫ ProjSpace.π S' n = pullback.snd f s := by
  letI : Algebra S S' := ψ.toAlgebra
  exact (ProjSpace.isPullback_map S S' n).lift_snd _ _ _

theorem emb_map :
    (letI : Algebra S S' := ψ.toAlgebra; emb 𝔓 S' s ψ hs ≫ ProjSpace.map S S' n) = pullback.fst f s ≫ 𝔓.toProj := by
  letI : Algebra S S' := ψ.toAlgebra
  exact (ProjSpace.isPullback_map S S' n).lift_fst _ _ _

theorem isPullback_emb :
    letI : Algebra S S' := ψ.toAlgebra
    IsPullback (pullback.fst f s) (emb 𝔓 S' s ψ hs) 𝔓.toProj (ProjSpace.map S S' n) := by
  letI : Algebra S S' := ψ.toAlgebra
  have e : Spec.map (CommRingCat.ofHom (algebraMap S S')) = s := hs.symm
  have sq : IsPullback (pullback.fst f s) (emb 𝔓 S' s ψ hs ≫ ProjSpace.π S' n)
      (𝔓.toProj ≫ ProjSpace.π S n) (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
    rw [emb_π, 𝔓.toProj_π, e]
    exact IsPullback.of_hasPullback f s
  exact IsPullback.of_bot sq (emb_map 𝔓 S' s ψ hs).symm (ProjSpace.isPullback_map S S' n)

theorem isClosedImmersion_emb (hci : IsClosedImmersion 𝔓.toProj) : IsClosedImmersion (emb 𝔓 S' s ψ hs) :=
  MorphismProperty.of_isPullback (isPullback_emb 𝔓 S' s ψ hs) hci

theorem ker_emb_ideal (hci : IsClosedImmersion 𝔓.toProj)
    (I₀ : Ideal (MvPolynomial (Fin (n + 1)) S)) (hI₀ : ∀ p ∈ I₀, ∀ d : ℕ, homogeneousComponent d p ∈ I₀)
    (hker : ∀ i : Fin (n + 1),
        (Scheme.Hom.ker 𝔓.toProj).ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (MvPolynomial.X i) (ProjSpace.X_mem_one S n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) S) (hF : F.IsHomogeneous d),
          F ∈ I₀ ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (MvPolynomial.X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) })
    (i : Fin (n + 1)) :
    (Scheme.Hom.ker (emb 𝔓 S' s ψ hs)).ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i) (ProjSpace.X_mem_one S' n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) S') (hF : F.IsHomogeneous d),
          F ∈ I₀.map (MvPolynomial.map ψ) ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) } := by
  letI : Algebra S S' := ψ.toAlgebra
  haveI : IsClosedImmersion 𝔓.toProj := hci
  obtain ⟨𝓙, h𝓙⟩ := AlgebraicGeometry.ProjSpace.exists_idealSheafData_ideal_basicOpen_eq_span n S'
    (I₀.map (MvPolynomial.map (algebraMap S S')))
  have h1 : 𝓙 = (Scheme.Hom.ker 𝔓.toProj).comap (ProjSpace.map S S' n) :=
    AlgebraicGeometry.ProjSpace.eq_comap_map_of_ideal_basicOpen_eq_span n S S' I₀ hI₀ _ hker 𝓙 h𝓙
  have h2 : Scheme.Hom.ker (emb 𝔓 S' s ψ hs) = (Scheme.Hom.ker 𝔓.toProj).comap (ProjSpace.map S S' n) := by
    have sq := (isPullback_emb 𝔓 S' s ψ hs).flip
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion 𝔓.toProj (ProjSpace.map S S' n), ← sq.isoPullback_hom_fst,
      Scheme.Hom.ker_comp_of_isIso]
  rw [h2, ← h1]
  exact h𝓙 i

theorem app_emb_eq_zero (hci : IsClosedImmersion 𝔓.toProj)
    (I₀ : Ideal (MvPolynomial (Fin (n + 1)) S)) (hI₀ : ∀ p ∈ I₀, ∀ d : ℕ, homogeneousComponent d p ∈ I₀)
    (hker : ∀ i : Fin (n + 1),
        (Scheme.Hom.ker 𝔓.toProj).ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (MvPolynomial.X i) (ProjSpace.X_mem_one S n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) S) (hF : F.IsHomogeneous d),
          F ∈ I₀ ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) (MvPolynomial.X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) })
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) S') (hF : F.IsHomogeneous d) (hFI : F ∈ I₀.map (MvPolynomial.map ψ))
    (i : Fin (n + 1)) :
    (emb 𝔓 S' s ψ hs).app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i))
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i))
        (HomogeneousLocalization.mk
          { deg := d
            num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
            den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
            den_mem := ⟨d, rfl⟩ })) = 0 := by
  haveI : IsClosedImmersion (emb 𝔓 S' s ψ hs) := isClosedImmersion_emb 𝔓 S' s ψ hs hci
  have hk := Scheme.Hom.ker_apply (emb 𝔓 S' s ψ hs)
    ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i),
      Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i) (ProjSpace.X_mem_one S' n i) one_pos⟩
  rw [ker_emb_ideal 𝔓 S' s ψ hs hci I₀ hI₀ hker i] at hk
  have hmem : (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i))
        (HomogeneousLocalization.mk
          { deg := d
            num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
            den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
            den_mem := ⟨d, rfl⟩ }) ∈
      Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) S') (hF : F.IsHomogeneous d),
          F ∈ I₀.map (MvPolynomial.map ψ) ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) } :=
    Ideal.subset_span ⟨d, F, hF, hFI, rfl⟩
  rw [hk] at hmem
  exact RingHom.mem_ker.mp hmem

end Emb

section HS

variable {n : ℕ} {h : ℕ → ℕ} (H : Scheme.{0}) (pH : H ⟶ Spec (CommRingCat.of ℤ))
  (ptH : ∀ (A : Type) [CommRing A], Point A n h ≃ (Spec (CommRingCat.of A) ⟶ H))
  (hoverH : ∀ (A : Type) [CommRing A] (x : Point A n h), ptH A x ≫ pH = Spec.map (CommRingCat.ofHom (algebraMap ℤ A)))
  (S : Type) [CommRing S]

abbrev HS : Scheme.{0} := pullback pH (Spec.map (CommRingCat.ofHom (algebraMap ℤ S)))

abbrev πHS : HS H pH S ⟶ Spec (CommRingCat.of S) := pullback.snd _ _

theorem int_comp {A : Type} [CommRing A] (ψ : S →+* A) :
    Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ S)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ A)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.ext_int (ψ.comp (algebraMap ℤ S)) (algebraMap ℤ A)]

def hilbertSchemePointEquiv (A : Type) [CommRing A] (ψ : S →+* A) :
    Point A n h ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom ψ)) (πHS H pH S) where
  toFun p := ⟨pullback.lift (ptH A p) (Spec.map (CommRingCat.ofHom ψ)) (by rw [hoverH, int_comp]),
    pullback.lift_snd _ _ _⟩
  invFun v := (ptH A).symm (v.1 ≫ pullback.fst _ _)
  left_inv p := by
    change (ptH A).symm (pullback.lift _ _ _ ≫ pullback.fst _ _) = p
    rw [pullback.lift_fst]
    exact Equiv.symm_apply_apply _ _
  right_inv v := by
    apply Subtype.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = v.1 ≫ pullback.fst _ _
      rw [pullback.lift_fst]
      exact Equiv.apply_symm_apply _ _
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = v.1 ≫ pullback.snd _ _
      rw [pullback.lift_snd]
      exact v.2.symm

theorem hilbertSchemePointEquiv_fst (A : Type) [CommRing A] (ψ : S →+* A) (p : Point A n h) :
    (hilbertSchemePointEquiv H pH ptH hoverH S A ψ p).1 ≫ pullback.fst _ _ = ptH A p :=
  pullback.lift_fst _ _ _

theorem hilbertSchemePointEquiv_symm_apply (A : Type) [CommRing A] (ψ : S →+* A)
    (v : SchemeHomOver (Spec.map (CommRingCat.ofHom ψ)) (πHS H pH S)) :
    (hilbertSchemePointEquiv H pH ptH hoverH S A ψ).symm v = (ptH A).symm (v.1 ≫ pullback.fst _ _) := rfl

include hoverH in
theorem hilbertSchemePointEquiv_naturality
    (hnatH : ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (x : Point A n h) (y : Point B n h),
      y.I = Ideal.map (MvPolynomial.map φ) x.I ↔ ptH B y = Spec.map (CommRingCat.ofHom φ) ≫ ptH A x)
    (A B : Type) [CommRing A] [CommRing B] (ψ : S →+* A) (φ : A →+* B) (P : Point A n h) (Q : Point B n h)
    (hQ : Q.I = Ideal.map (MvPolynomial.map φ) P.I) :
    (hilbertSchemePointEquiv H pH ptH hoverH S B (φ.comp ψ) Q).1 = Spec.map (CommRingCat.ofHom φ) ≫ (hilbertSchemePointEquiv H pH ptH hoverH S A ψ P).1 := by
  apply pullback.hom_ext
  · rw [Category.assoc, hilbertSchemePointEquiv_fst, hilbertSchemePointEquiv_fst]
    exact (hnatH A B φ P Q).mp hQ
  · rw [Category.assoc]
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _ ≫ pullback.lift _ _ _ ≫ pullback.snd _ _
    rw [pullback.lift_snd, pullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end HS

section Poly

theorem cast_hilbertFunctionOf (n : ℕ) (P : Polynomial ℚ) {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (d₁ : ℕ) (hd₁ : ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ))
    (m e : ℕ) (hm : m ≤ e) (h1 : d₁ ≤ e) :
    ((hilbertFunctionOf n P m e : ℕ) : ℚ) = P.eval (e : ℚ) := by
  have hPe := hd₁ e h1
  simp only [hilbertFunctionOf, if_neg (not_lt.mpr hm)]
  rw [← hPe, Int.floor_natCast, Int.toNat_natCast]

theorem poly_eq_of_eval_eq (P Q : Polynomial ℚ) (N : ℕ)
    (h : ∀ d : ℕ, N ≤ d → P.eval (d : ℚ) = Q.eval (d : ℚ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((N + k : ℕ) : ℚ)) ?_ ?_
  · intro a b hab
    have hab' : ((N + a : ℕ) : ℚ) = ((N + b : ℕ) : ℚ) := hab
    have : N + a = N + b := by exact_mod_cast hab'
    omega
  · intro k
    exact h (N + k) (Nat.le_add_right N k)

theorem ringHom_eq_of_specMap_eq₂ {R A : Type} [CommRing R] [CommRing A] {ψ ψ' : R →+* A}
    (h : Spec.map (CommRingCat.ofHom ψ) = Spec.map (CommRingCat.ofHom ψ')) : ψ = ψ' := by
  have := Spec.map_inj.mp h
  exact congrArg CommRingCat.Hom.hom this

theorem exists_isUnit_of_span_eq_top {A : Type} [CommRing A] {J : Type} (r : J → A)
    (hr : Ideal.span (Set.range r) = ⊤) (k : Type) [Field k] [Algebra A k] :
    ∃ j, IsUnit (algebraMap A k (r j)) := by
  by_contra hall
  simp only [not_exists] at hall
  have h0 : ∀ j, algebraMap A k (r j) = 0 := fun j => by
    by_contra hne
    exact hall j (isUnit_iff_ne_zero.mpr hne)
  have hmap : Ideal.map (algebraMap A k) (Ideal.span (Set.range r)) = ⊥ := by
    rw [Ideal.map_span, Ideal.span_eq_bot]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact h0 j
  rw [hr, Ideal.map_top] at hmap
  exact top_ne_bot hmap

end Poly

section MapComp

theorem projMap_congr {A C : Type} [CommRing A] [CommRing C] {n : ℕ}
    (φ ψ : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) C)
    (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) C) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).map φ)
    (hψ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) C) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).map ψ) (h : φ = ψ) :
    Proj.map φ hφ = Proj.map ψ hψ := by
  subst h; rfl

theorem mvMapGraded_comp (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (n : ℕ) :
    (ProjSpace.mvMapGraded B C n).comp (ProjSpace.mvMapGraded A B n) = ProjSpace.mvMapGraded A C n := by
  ext p : 1
  change MvPolynomial.map (algebraMap B C) (MvPolynomial.map (algebraMap A B) p) = MvPolynomial.map (algebraMap A C) p
  rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]

theorem map_comp_map (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (n : ℕ) :
    ProjSpace.map B C n ≫ ProjSpace.map A B n = ProjSpace.map A C n := by
  rw [ProjSpace.map_eq, ProjSpace.map_eq, ProjSpace.map_eq, ← Proj.map_comp]
  exact projMap_congr _ _ _ _ (mvMapGraded_comp A B C n)

end MapComp

section Main

theorem preimage_spec {S S' : Type} [CommRing S] [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) :
    s = Spec.map (CommRingCat.ofHom (Spec.preimage s).hom) := by
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]

set_option maxHeartbeats 6400000 in
theorem main
    (S : Type) [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    [Flat f] [LocallyOfFinitePresentation f]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (P : Polynomial ℚ) :
    ∃ (C : Scheme.{0}) (πC : C ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{0}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) →
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)) →
          SchemeHomOver s πC),
      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (Z'' : Scheme.{0}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (hHP'' : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S'' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι'' ≫ pullback.snd f s'')
              (Nat.rec (motive := fun _ => Z''.Modules) (𝟙_ Z''.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι'' ≫ pullback.fst f s'')).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'' hHP'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp hHP).1) ∧
      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πC),
        ∃ (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ))),
          pt S' s Z ι hι hfl hfp hHP = x) ∧
      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{0}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (hHP' : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι' ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z'.Modules) (𝟙_ Z'.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι' ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ))),
        pt S' s Z ι hι hfl hfp hHP = pt S' s Z' ι' hι' hfl' hfp' hHP' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) ∧
      IsProper πC ∧ LocallyOfFinitePresentation πC := by
  classical
  obtain ⟨n, 𝔓, hci⟩ := hX₂
  haveI := hci

  obtain ⟨D4, hD4⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_uniform_cover_forall_geomFibre_ideal_eq_point_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation n
  by_cases hPn : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)
  ·
    obtain ⟨D1, hD1⟩ :=
      AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_isProper_locallyOfFinitePresentation_hilbertFunctionOf n P hPn
    obtain ⟨D2, hD2⟩ :=
      AlgebraicGeometry.HilbertFunctor.exists_closedImmersion_flat_lfp_forall_mem_iff_ker_ideal_eq_of_point_hilbertFunctionOf n P hPn
    obtain ⟨D3, hD3⟩ :=
      AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_span_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation n P hPn
    obtain ⟨K₀, _, I₁, hI₁, d₁, hd₁⟩ := hPn
    obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ : ∃ m : ℕ, D1 ≤ m ∧ D2 ≤ m ∧ D3 ≤ m ∧ D4 P ≤ m ∧ d₁ ≤ m :=
      ⟨D1 + D2 + D3 + D4 P + d₁, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨H, pH, ptH, hbcH, hnatH, hoverH, hpropH, hlfpH, -, -⟩ := hD1 m hm1
    obtain ⟨Φ, hΦ1, hΦ2, hΦ3, hΦ4, hΦ5, hΦ6⟩ := hD2 m hm2
    have hK4 := hD3 m hm3

    haveI : LocallyOfFinitePresentation (𝔓.toProj ≫ ProjSpace.π S n) := by rw [𝔓.toProj_π]; infer_instance
    obtain ⟨I₀, hfg, hI₀, hker⟩ :=
      AlgebraicGeometry.ProjSpace.exists_ideal_fg_forall_ker_ideal_basicOpen_eq_span_of_isClosedImmersion S n X 𝔓.toProj

    obtain ⟨C, ιC, hCci, hClfp, hC⟩ :=
      AlgebraicGeometry.HilbertFunctor.exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg
        S n (hilbertFunctionOf n P m) hbcH (HS H pH S) (πHS H pH S) (hilbertSchemePointEquiv H pH ptH hoverH S)
        (hilbertSchemePointEquiv_naturality H pH ptH hoverH S hnatH) I₀ hI₀ hfg m
    haveI := hCci
    haveI := hClfp
    haveI : IsProper pH := hpropH
    haveI : LocallyOfFinitePresentation pH := hlfpH

    have KEY : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{0}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
        LocallyOfFinitePresentation (ι ≫ pullback.snd f s) →
        (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)) →
        ∃ p : Point S' n (hilbertFunctionOf n P m),
          (∃ c : Spec (CommRingCat.of S') ⟶ C, c ≫ ιC = (hilbertSchemePointEquiv H pH ptH hoverH S S' (Spec.preimage s).hom p).1) ∧
          (∃ φ : (Φ S' p).1 ≅ Z, φ.hom ≫ ι ≫ emb 𝔓 S' s (Spec.preimage s).hom (preimage_spec s) = (Φ S' p).2) := by
      intro S' _ s Z ι hι hfl hfp hHP
      have hs := preimage_spec s
      letI algS' : Algebra S S' := (Spec.preimage s).hom.toAlgebra
      haveI hj : IsClosedImmersion (emb 𝔓 S' s (Spec.preimage s).hom hs) :=
        isClosedImmersion_emb 𝔓 S' s (Spec.preimage s).hom hs hci
      haveI hιZ : IsClosedImmersion (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) := inferInstance
      have hπ : (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n = ι ≫ pullback.snd f s := by
        rw [Category.assoc, emb_π]
      have hflZ : Flat ((ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n) := by rw [hπ]; exact hfl
      have hfpZ : LocallyOfFinitePresentation ((ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n) := by
        rw [hπ]; exact hfp

      obtain ⟨J, _, r, hr, hJ⟩ := hD4 S' Z (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) hιZ hflZ hfpZ

      have fib : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra S' k]
          (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) (e : Zk ⟶ Z),
          IsClosedImmersion ιk →
          IsPullback e (ιk ≫ ProjSpace.π k n) ((ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n)
            (Spec.map (CommRingCat.ofHom (algebraMap S' k))) →
          e ≫ (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) = ιk ≫ ProjSpace.map S' k n →
          ∃ q : Point k n (hilbertFunctionOf n P m), ∀ (d : ℕ), m ≤ d →
            ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
              (F ∈ q.I ↔ ∀ i : Fin (n + 1),
              (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
                ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })) = 0) := by
        intro k _ _ _ Zk ιk e hιk hpb hcomm
        obtain ⟨j₀, hj₀⟩ := exists_isUnit_of_span_eq_top r hr k
        obtain ⟨Pj, hPjreal, hPj⟩ := hJ j₀

        obtain ⟨q₁, Zk₁, ιk₁, e₁, hιk₁, hpb₁, hcomm₁, hZk₁⟩ := hPj (D4 Pj) le_rfl k hj₀
        have hpb₁' : IsPullback e₁ (ιk₁ ≫ ProjSpace.π k n) (ι ≫ pullback.snd f s)
            (Spec.map (CommRingCat.ofHom (algebraMap S' k))) := by rw [← hπ]; exact hpb₁
        obtain ⟨d₀, hd₀⟩ :=
          AlgebraicGeometry.exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point_geomFibre_of_hom
            S f 𝓛X hX₁ 𝔓 S' s (Spec.preimage s).hom hs Z ι (emb 𝔓 S' s (Spec.preimage s).hom hs)
            (emb_π 𝔓 S' s _ hs) (emb_map 𝔓 S' s _ hs) k (algebraMap S' k) Pj (D4 Pj) q₁ Zk₁ ιk₁ hιk₁ e₁ hpb₁'
            hcomm₁.symm hZk₁
        obtain ⟨d₀', hd₀'⟩ := hHP k (algebraMap S' k)
        obtain ⟨Kj, _, Ij, hIj, dj, hdj⟩ := hPjreal
        have hPeq : Pj = P := by
          refine poly_eq_of_eval_eq Pj P (d₀ + d₀' + D4 Pj + dj) fun d hd => ?_
          have a := hd₀ d (by omega)
          have b := hd₀' d (by omega)
          have c := cast_hilbertFunctionOf n Pj Ij dj hdj (D4 Pj) d (by omega) (by omega)
          rw [← c, ← a]
          exact b
        subst hPeq

        obtain ⟨q, Zk₂, ιk₂, e₂, hιk₂, hpb₂, hcomm₂, hZk₂⟩ := hPj m hm4 k hj₀
        obtain ⟨φ, hφ₁, -⟩ :=
          AlgebraicGeometry.ProjSpace.exists_iso_hom_comp_eq_of_isPullback_of_comp_eq_map n S' k Z
            (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) Zk₂ ιk₂ e₂ hpb₂ hcomm₂ Zk ιk e hpb hcomm
        refine ⟨q, fun d hd F hF => ?_⟩
        rw [hZk₂ d hd F hF]
        refine forall_congr' fun i => ?_
        rw [← hφ₁, Scheme.Hom.comp_app]
        change φ.hom.app _ (ιk.app _ _) = 0 ↔ _
        constructor
        · intro h0
          apply (ConcreteCategory.bijective_of_isIso
            (φ.hom.app (ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))).1
          rw [h0, map_zero]
        · intro h0
          rw [h0, map_zero]
      obtain ⟨p, hp⟩ := hK4 S' Z (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) hιZ hflZ hfpZ fib

      haveI := (hΦ1 S' p).1
      have hK5 : Scheme.Hom.ker (Φ S' p).2 = Scheme.Hom.ker (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) :=
        AlgebraicGeometry.ProjSpace.eq_ker_of_ideal_basicOpen_eq_span_of_isClosedImmersion n S' Z _ hιZ m _
          (fun i => by rw [hΦ6 S' p i, hp])
      haveI := IsClosedImmersion.isIso_lift (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) (Φ S' p).2 hK5.symm
      refine ⟨p, ?_, ⟨asIso (IsClosedImmersion.lift (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) (Φ S' p).2 hK5.symm.le), ?_⟩⟩
      ·
        refine (hC S' (Spec.preimage s).hom p).mpr ?_
        intro d hd F hFI hF
        rw [hp]
        refine Ideal.subset_span ⟨d, hF, hd, fun i => ?_⟩
        have h0 := app_emb_eq_zero 𝔓 S' s (Spec.preimage s).hom hs hci I₀ hI₀ hker d F hF hFI i
        rw [Scheme.Hom.comp_app]
        change ι.app _ ((emb 𝔓 S' s (Spec.preimage s).hom hs).app _ _) = 0
        rw [h0, map_zero]
      · exact IsClosedImmersion.lift_fac (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) (Φ S' p).2 hK5.symm.le

    let ptF : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{0}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
        LocallyOfFinitePresentation (ι ≫ pullback.snd f s) →
        (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)) →
        SchemeHomOver s (ιC ≫ πHS H pH S) :=
      fun S' _ s Z ι hι hfl hfp hHP =>
        ⟨(KEY S' s Z ι hι hfl hfp hHP).choose_spec.1.choose, by
          rw [← Category.assoc, (KEY S' s Z ι hι hfl hfp hHP).choose_spec.1.choose_spec]
          exact (hilbertSchemePointEquiv H pH ptH hoverH S S' (Spec.preimage s).hom _).2.trans (preimage_spec s).symm⟩
    refine ⟨C, ιC ≫ πHS H pH S, ptF, ?_, ?_, ?_, inferInstance, inferInstance⟩
    ·
      intro S' S'' _ _ ψ' s s'' hs' Z ι hι hfl hfp hHP Z'' ι'' hι'' hfl'' hfp'' hHP'' e hpb hcomm
      have hs := preimage_spec s
      have hs'' := preimage_spec s''

      letI algS' : Algebra S S' := (Spec.preimage s).hom.toAlgebra
      letI alg'' : Algebra S' S'' := ψ'.toAlgebra
      letI algS'' : Algebra S S'' := (Spec.preimage s'').hom.toAlgebra
      have hψeq : (Spec.preimage s'').hom = ψ'.comp (Spec.preimage s).hom := by
        apply ringHom_eq_of_specMap_eq₂
        rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hs, hs']
        exact hs''.symm
      haveI : IsScalarTower S S' S'' := IsScalarTower.of_algebraMap_eq (fun x => by
        change (Spec.preimage s'').hom x = ψ' ((Spec.preimage s).hom x)
        rw [hψeq]; rfl)
      haveI hj : IsClosedImmersion (emb 𝔓 S' s (Spec.preimage s).hom hs) :=
        isClosedImmersion_emb 𝔓 S' s (Spec.preimage s).hom hs hci
      haveI hj'' : IsClosedImmersion (emb 𝔓 S'' s'' (Spec.preimage s'').hom hs'') :=
        isClosedImmersion_emb 𝔓 S'' s'' (Spec.preimage s'').hom hs'' hci

      have hembc : pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ')) (𝟙 _)
            (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs']) ≫
          emb 𝔓 S' s (Spec.preimage s).hom hs =
          emb 𝔓 S'' s'' (Spec.preimage s'').hom hs'' ≫ ProjSpace.map S' S'' n := by
        apply (ProjSpace.isPullback_map S S' n).hom_ext
        · rw [Category.assoc, emb_map, Category.assoc, map_comp_map S S' S'' n, emb_map]
          delta pullback.map
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, Category.id_comp]
        · rw [Category.assoc, emb_π, Category.assoc, (ProjSpace.isPullback_map S' S'' n).w, ← Category.assoc, emb_π]
          delta pullback.map
          rw [pullback.lift_snd]

      have hsp := (KEY S' s Z ι hι hfl hfp hHP).choose_spec
      have hsp'' := (KEY S'' s'' Z'' ι'' hι'' hfl'' hfp'' hHP'').choose_spec
      obtain ⟨φ, hφ⟩ := hsp.2
      obtain ⟨φ'', hφ''⟩ := hsp''.2
      haveI := (hΦ1 S' (KEY S' s Z ι hι hfl hfp hHP).choose).1
      obtain ⟨q, hq⟩ := hbcH S' S'' ψ' (KEY S' s Z ι hι hfl hfp hHP).choose
      obtain ⟨eq, hpbq, hcommq⟩ := hΦ3 S' S'' (KEY S' s Z ι hι hfl hfp hHP).choose q hq

      have t : IsPullback φ.hom ((Φ S' (KEY S' s Z ι hι hfl hfp hHP).choose).2 ≫ ProjSpace.π S' n)
          ((ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n) (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← Category.assoc, hφ]⟩
      have h₁ := hpbq.paste_horiz t
      rw [Category.comp_id] at h₁
      have h₂ : IsPullback e ((ι'' ≫ emb 𝔓 S'' s'' (Spec.preimage s'').hom hs'') ≫ ProjSpace.π S'' n)
          ((ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n)
          (Spec.map (CommRingCat.ofHom (algebraMap S' S''))) := by
        rw [Category.assoc, emb_π, Category.assoc, emb_π]
        exact hpb
      obtain ⟨E, hE₁, -⟩ :=
        AlgebraicGeometry.ProjSpace.exists_iso_hom_comp_eq_of_isPullback_of_comp_eq_map n S' S'' Z
          (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs)
          (Φ S'' q).1 (Φ S'' q).2 (eq ≫ φ.hom) h₁ (by rw [Category.assoc, hφ, hcommq])
          Z'' (ι'' ≫ emb 𝔓 S'' s'' (Spec.preimage s'').hom hs'') e h₂
          (by rw [← Category.assoc, ← hcomm, Category.assoc, hembc, Category.assoc])
      have hpq : (KEY S'' s'' Z'' ι'' hι'' hfl'' hfp'' hHP'').choose = q := by
        refine hΦ2 S'' _ q ⟨φ'' ≪≫ E.symm, ?_⟩
        rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, E.inv_comp_eq.mpr hE₁.symm, hφ'']

      change (KEY S'' s'' Z'' ι'' hι'' hfl'' hfp'' hHP'').choose_spec.1.choose =
        Spec.map (CommRingCat.ofHom ψ') ≫ (KEY S' s Z ι hι hfl hfp hHP).choose_spec.1.choose
      rw [← cancel_mono ιC, hsp''.1.choose_spec, Category.assoc, hsp.1.choose_spec, hpq,
        ← hilbertSchemePointEquiv_naturality H pH ptH hoverH S hnatH S' S'' (Spec.preimage s).hom ψ' _ q hq]
      apply pullback.hom_ext
      · rw [hilbertSchemePointEquiv_fst, hilbertSchemePointEquiv_fst]
      · rw [(hilbertSchemePointEquiv H pH ptH hoverH S S'' (Spec.preimage s'').hom q).2,
          (hilbertSchemePointEquiv H pH ptH hoverH S S'' (ψ'.comp (Spec.preimage s).hom) q).2, hψeq]
    ·
      intro S' _ s x
      have hs := preimage_spec s
      letI algS' : Algebra S S' := (Spec.preimage s).hom.toAlgebra

      let v : SchemeHomOver (Spec.map (CommRingCat.ofHom (Spec.preimage s).hom)) (πHS H pH S) :=
        ⟨x.1 ≫ ιC, by rw [Category.assoc]; exact x.2.trans hs⟩
      let p : Point S' n (hilbertFunctionOf n P m) := (hilbertSchemePointEquiv H pH ptH hoverH S S' (Spec.preimage s).hom).symm v
      have hpv : (hilbertSchemePointEquiv H pH ptH hoverH S S' (Spec.preimage s).hom p).1 = x.1 ≫ ιC := by
        change (hilbertSchemePointEquiv H pH ptH hoverH S S' (Spec.preimage s).hom ((hilbertSchemePointEquiv H pH ptH hoverH S S' _).symm v)).1 = _
        rw [Equiv.apply_symm_apply]
      have hcond := (hC S' (Spec.preimage s).hom p).mp ⟨x.1, hpv.symm⟩
      haveI := (hΦ1 S' p).1
      haveI hj : IsClosedImmersion (emb 𝔓 S' s (Spec.preimage s).hom hs) :=
        isClosedImmersion_emb 𝔓 S' s (Spec.preimage s).hom hs hci

      have hle : Scheme.Hom.ker (emb 𝔓 S' s (Spec.preimage s).hom hs) ≤ Scheme.Hom.ker (Φ S' p).2 := by
        refine Scheme.IdealSheafData.le_of_iSup_eq_top
          (fun i : Fin (n + 1) => (⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i),
            Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S') (MvPolynomial.X i)
              (ProjSpace.X_mem_one S' n i) one_pos⟩ : (PPn S' n).affineOpens))
          (Proj.iSup_basicOpen_eq_top _ (fun i => MvPolynomial.X i) (ProjSpace.irrelevant_le_span_X S' n)) fun i => ?_
        rw [ker_emb_ideal 𝔓 S' s (Spec.preimage s).hom hs hci I₀ hI₀ hker i, hΦ6 S' p i]
        apply Ideal.span_mono
        rintro _ ⟨d, F, hF, hFI, rfl⟩
        by_cases hmd : m ≤ d
        · exact ⟨d, F, hF, hcond d hmd F hFI hF, rfl⟩
        ·
          have hdm : d ≤ m := le_of_lt (not_le.mp hmd)
          have hG : (MvPolynomial.X i ^ (m - d) * F).IsHomogeneous m := by
            have := (MvPolynomial.isHomogeneous_X_pow i (m - d)).mul hF
            rwa [Nat.sub_add_cancel hdm] at this
          refine ⟨m, MvPolynomial.X i ^ (m - d) * F, hG, hcond m le_rfl _ (Ideal.mul_mem_left _ _ hFI) hG, ?_⟩
          congr 1
          apply HomogeneousLocalization.val_injective
          simp only [HomogeneousLocalization.val_mk]
          rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [OneMemClass.coe_one, one_mul]
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hdm]
      let ι : (Φ S' p).1 ⟶ pullback f s := IsClosedImmersion.lift (emb 𝔓 S' s (Spec.preimage s).hom hs) (Φ S' p).2 hle
      have hιfac : ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs = (Φ S' p).2 := IsClosedImmersion.lift_fac _ _ _
      have hιci : IsClosedImmersion ι := by
        haveI : IsClosedImmersion (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) := by rw [hιfac]; infer_instance
        exact IsClosedImmersion.of_comp ι (emb 𝔓 S' s (Spec.preimage s).hom hs)
      have hsnd : ι ≫ pullback.snd f s = (Φ S' p).2 ≫ ProjSpace.π S' n := by
        rw [← emb_π 𝔓 S' s (Spec.preimage s).hom hs, ← Category.assoc, hιfac]
      have hιfl : Flat (ι ≫ pullback.snd f s) := by rw [hsnd]; exact (hΦ1 S' p).2.1
      have hιfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s) := by rw [hsnd]; exact (hΦ1 S' p).2.2
      have hιHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => (Φ S' p).1.Modules) (𝟙_ (Φ S' p).1.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)) := by
        intro k _ _ sk
        letI : Algebra S' k := sk.toAlgebra
        obtain ⟨q, hq⟩ := hbcH S' k sk p
        obtain ⟨eq, hpbq, hcommq⟩ := hΦ3 S' k p q hq
        obtain ⟨d₀, hd₀⟩ :=
          AlgebraicGeometry.exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point_geomFibre_of_hom
            S f 𝓛X hX₁ 𝔓 S' s (Spec.preimage s).hom hs (Φ S' p).1 ι (emb 𝔓 S' s (Spec.preimage s).hom hs)
            (emb_π 𝔓 S' s _ hs) (emb_map 𝔓 S' s _ hs) k sk P m q (Φ k q).1 (Φ k q).2 (hΦ1 k q).1 eq
            (by rw [hsnd]; exact hpbq) (by rw [hιfac]; exact hcommq.symm) (hΦ5 k q)
        refine ⟨d₀ + m + d₁, fun d hd => ?_⟩
        rw [hd₀ d (by omega)]
        exact cast_hilbertFunctionOf n P I₁ d₁ hd₁ m d (by omega) (by omega)
      refine ⟨(Φ S' p).1, ι, hιci, hιfl, hιfp, hιHP, ?_⟩

      have hspec := (KEY S' s (Φ S' p).1 ι hιci hιfl hιfp hιHP).choose_spec
      obtain ⟨φZ, hφZ⟩ := hspec.2
      have hpZ : (KEY S' s (Φ S' p).1 ι hιci hιfl hιfp hιHP).choose = p := by
        refine hΦ2 S' _ p ⟨φZ, ?_⟩
        rw [← hιfac]
        exact hφZ
      apply Subtype.ext
      change (KEY S' s (Φ S' p).1 ι hιci hιfl hιfp hιHP).choose_spec.1.choose = x.1
      rw [← cancel_mono ιC, hspec.1.choose_spec, hpZ, hpv]
    ·
      intro S' _ s Z Z' ι ι' hι hι' hfl hfl' hfp hfp' hHP hHP' heq
      have hs := preimage_spec s
      haveI hj : IsClosedImmersion (emb 𝔓 S' s (Spec.preimage s).hom hs) :=
        isClosedImmersion_emb 𝔓 S' s (Spec.preimage s).hom hs hci
      have hsp := (KEY S' s Z ι hι hfl hfp hHP).choose_spec
      have hsp' := (KEY S' s Z' ι' hι' hfl' hfp' hHP').choose_spec
      obtain ⟨φ, hφ⟩ := hsp.2
      obtain ⟨φ', hφ'⟩ := hsp'.2
      have hcc : (KEY S' s Z ι hι hfl hfp hHP).choose_spec.1.choose =
          (KEY S' s Z' ι' hι' hfl' hfp' hHP').choose_spec.1.choose := congrArg Subtype.val heq
      have hpt : (hilbertSchemePointEquiv H pH ptH hoverH S S' (Spec.preimage s).hom (KEY S' s Z ι hι hfl hfp hHP).choose).1 =
          (hilbertSchemePointEquiv H pH ptH hoverH S S' (Spec.preimage s).hom (KEY S' s Z' ι' hι' hfl' hfp' hHP').choose).1 := by
        rw [← hsp.1.choose_spec, ← hsp'.1.choose_spec, hcc]
      have hpp : (KEY S' s Z ι hι hfl hfp hHP).choose = (KEY S' s Z' ι' hι' hfl' hfp' hHP').choose :=
        (hilbertSchemePointEquiv H pH ptH hoverH S S' (Spec.preimage s).hom).injective (Subtype.ext hpt)
      have hk : Scheme.Hom.ker (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) =
          Scheme.Hom.ker (ι' ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) := by
        have e1 : Scheme.Hom.ker (Φ S' (KEY S' s Z ι hι hfl hfp hHP).choose).2 =
            Scheme.Hom.ker (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) := by
          rw [← hφ, Scheme.Hom.ker_comp_of_isIso]
        have e2 : Scheme.Hom.ker (Φ S' (KEY S' s Z' ι' hι' hfl' hfp' hHP').choose).2 =
            Scheme.Hom.ker (ι' ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) := by
          rw [← hφ', Scheme.Hom.ker_comp_of_isIso]
        rw [← e1, ← e2, hpp]
      haveI : IsClosedImmersion (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) := inferInstance
      haveI : IsClosedImmersion (ι' ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) := inferInstance
      haveI := IsClosedImmersion.isIso_lift (ι' ≫ emb 𝔓 S' s (Spec.preimage s).hom hs)
        (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) hk.symm
      refine ⟨asIso (IsClosedImmersion.lift (ι' ≫ emb 𝔓 S' s (Spec.preimage s).hom hs)
        (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) hk.symm.le), ?_⟩
      have hfac := IsClosedImmersion.lift_fac (ι' ≫ emb 𝔓 S' s (Spec.preimage s).hom hs)
        (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) hk.symm.le
      rw [← Category.assoc] at hfac
      exact (cancel_mono (emb 𝔓 S' s (Spec.preimage s).hom hs)).mp hfac
  ·
    have hno : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{0}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
        LocallyOfFinitePresentation (ι ≫ pullback.snd f s) →
        (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)) →
        IsEmpty ↥(Spec (CommRingCat.of S')) := by
      intro S' _ s Z ι hι hfl hfp hHP
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨x⟩ := hne
      apply hPn

      let k : Type := AlgebraicClosure (FractionRing (S' ⧸ x.asIdeal))
      letI : Algebra S' k :=
        ((algebraMap (FractionRing (S' ⧸ x.asIdeal)) k).comp
          ((algebraMap (S' ⧸ x.asIdeal) (FractionRing (S' ⧸ x.asIdeal))).comp (Ideal.Quotient.mk x.asIdeal))).toAlgebra
      have hs := preimage_spec s
      letI algS' : Algebra S S' := (Spec.preimage s).hom.toAlgebra
      haveI hj : IsClosedImmersion (emb 𝔓 S' s (Spec.preimage s).hom hs) :=
        isClosedImmersion_emb 𝔓 S' s (Spec.preimage s).hom hs hci
      haveI hιZ : IsClosedImmersion (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) := inferInstance
      have hπ : (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n = ι ≫ pullback.snd f s := by
        rw [Category.assoc, emb_π]
      have hflZ : Flat ((ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n) := by rw [hπ]; exact hfl
      have hfpZ : LocallyOfFinitePresentation ((ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) ≫ ProjSpace.π S' n) := by
        rw [hπ]; exact hfp
      obtain ⟨J, _, r, hr, hJ⟩ := hD4 S' Z (ι ≫ emb 𝔓 S' s (Spec.preimage s).hom hs) hιZ hflZ hfpZ
      obtain ⟨j₀, hj₀⟩ := exists_isUnit_of_span_eq_top r hr k
      obtain ⟨Pj, hPjreal, hPj⟩ := hJ j₀
      obtain ⟨q₁, Zk₁, ιk₁, e₁, hιk₁, hpb₁, hcomm₁, hZk₁⟩ := hPj (D4 Pj) le_rfl k hj₀
      have hpb₁' : IsPullback e₁ (ιk₁ ≫ ProjSpace.π k n) (ι ≫ pullback.snd f s)
          (Spec.map (CommRingCat.ofHom (algebraMap S' k))) := by rw [← hπ]; exact hpb₁
      obtain ⟨d₀, hd₀⟩ :=
        AlgebraicGeometry.exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point_geomFibre_of_hom
          S f 𝓛X hX₁ 𝔓 S' s (Spec.preimage s).hom hs Z ι (emb 𝔓 S' s (Spec.preimage s).hom hs)
          (emb_π 𝔓 S' s _ hs) (emb_map 𝔓 S' s _ hs) k (algebraMap S' k) Pj (D4 Pj) q₁ Zk₁ ιk₁ hιk₁ e₁ hpb₁'
          hcomm₁.symm hZk₁
      obtain ⟨d₀', hd₀'⟩ := hHP k (algebraMap S' k)
      obtain ⟨Kj, hKj, Ij, hIj, dj, hdj⟩ := hPjreal
      have hPeq : Pj = P := by
        refine poly_eq_of_eval_eq Pj P (d₀ + d₀' + D4 Pj + dj) fun d hd => ?_
        have a := hd₀ d (by omega)
        have b := hd₀' d (by omega)
        have c := cast_hilbertFunctionOf n Pj Ij dj hdj (D4 Pj) d (by omega) (by omega)
        rw [← c, ← a]
        exact b
      subst hPeq
      exact ⟨Kj, hKj, Ij, hIj, dj, hdj⟩
    refine ⟨∅, Scheme.emptyTo _, fun S' _ s Z ι hι hfl hfp hHP =>
        haveI := hno S' s Z ι hι hfl hfp hHP
        ⟨(isInitialOfIsEmpty (X := Spec (CommRingCat.of S'))).to ∅, isInitialOfIsEmpty.hom_ext _ _⟩,
      ?_, ?_, ?_, inferInstance, inferInstance⟩
    · intro S' S'' _ _ ψ' s s'' hs' Z ι hι hfl hfp hHP Z'' ι'' hι'' hfl'' hfp'' hHP'' e hpb hcomm
      haveI := hno S'' s'' Z'' ι'' hι'' hfl'' hfp'' hHP''
      exact isInitialOfIsEmpty.hom_ext _ _
    · intro S' _ s x
      haveI hE : IsEmpty ↥(Spec (CommRingCat.of S')) := x.1.base.hom.1.isEmpty
      haveI : IsEmpty ↥(pullback f s) := (pullback.snd f s).base.hom.1.isEmpty
      refine ⟨pullback f s, 𝟙 _, inferInstance, ?_, ?_, ?_, ?_⟩
      · rw [Category.id_comp]; infer_instance
      · rw [Category.id_comp]; infer_instance
      · intro k _ _ sk
        exact (hE.false (⟨RingHom.ker sk, RingHom.ker_isPrime sk⟩ : ↥(Spec (CommRingCat.of S')))).elim
      · exact Subtype.ext (isInitialOfIsEmpty.hom_ext _ _)
    · intro S' _ s Z Z' ι ι' hι hι' hfl hfl' hfp hfp' hHP hHP' heq
      haveI := hno S' s Z ι hι hfl hfp hHP
      haveI : IsEmpty ↥Z := (ι ≫ pullback.snd f s).base.hom.1.isEmpty
      haveI : IsEmpty ↥Z' := (ι' ≫ pullback.snd f s).base.hom.1.isEmpty
      exact ⟨(isInitialOfIsEmpty (X := Z)).uniqueUpToIso (isInitialOfIsEmpty (X := Z')),
        isInitialOfIsEmpty.hom_ext _ _⟩

end Main

end HilbP

end

theorem solution
    (S : Type) [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    [Flat f] [LocallyOfFinitePresentation f]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (P : Polynomial ℚ) :
    ∃ (C : Scheme.{0}) (πC : C ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{0}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) →
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)) →
          SchemeHomOver s πC),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (Z'' : Scheme.{0}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (hHP'' : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S'' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι'' ≫ pullback.snd f s'')
              (Nat.rec (motive := fun _ => Z''.Modules) (𝟙_ Z''.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι'' ≫ pullback.fst f s'')).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'' hHP'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp hHP).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πC),
        ∃ (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ))),
          pt S' s Z ι hι hfl hfp hHP = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{0}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (hHP' : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι' ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z'.Modules) (𝟙_ Z'.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι' ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ))),
        pt S' s Z ι hι hfl hfp hHP = pt S' s Z' ι' hι' hfl' hfp' hHP' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) ∧
      IsProper πC ∧ LocallyOfFinitePresentation πC :=
  HilbP.main S f 𝓛X hX₁ hX₂ P
end S_AlgebraicGeometry_exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPolynomial_eq_of_closedImmersionBySections
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open MonoidalCategory

theorem AlgebraicGeometry.exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPolynomial_eq_of_closedImmersionBySections
    (S : Type) [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    [Flat f] [LocallyOfFinitePresentation f]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (P : Polynomial ℚ) :
    ∃ (C : Scheme.{0}) (πC : C ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{0}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) →
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)) →
          SchemeHomOver s πC),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (Z'' : Scheme.{0}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (hHP'' : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S'' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι'' ≫ pullback.snd f s'')
              (Nat.rec (motive := fun _ => Z''.Modules) (𝟙_ Z''.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι'' ≫ pullback.fst f s'')).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'' hHP'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp hHP).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πC),
        ∃ (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ))),
          pt S' s Z ι hι hfl hfp hHP = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{0}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s))
          (hHP : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ)))
          (hHP' : (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
            ((Scheme.Modules.geomFibreH0Finrank (ι' ≫ pullback.snd f s)
              (Nat.rec (motive := fun _ => Z'.Modules) (𝟙_ Z'.Modules)
                (fun _ M => M ⊗ (Scheme.Modules.pullback (ι' ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
              P.eval (d : ℚ))),
        pt S' s Z ι hι hfl hfp hHP = pt S' s Z' ι' hι' hfl' hfp' hHP' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) ∧
      IsProper πC ∧ LocallyOfFinitePresentation πC := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPolynomial_eq_of_closedImmersionBySections.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPieces_of_closedImmersionBySections
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
p2m_open "CategoryTheory.MonoidalCategory"

theorem solution
    (S : Type) [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    [Flat f] [LocallyOfFinitePresentation f]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f) :
    ∃ (Hilb : Scheme.{0}) (πH : Hilb ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{0}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{0}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),

          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{0}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) ∧
      IsSeparated πH ∧ LocallyOfFinitePresentation πH ∧

      (∀ Pℚ : Polynomial ℚ, ∃ U : Hilb.Opens, IsClosed (U : Set Hilb) ∧ QuasiCompact (U.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          (Set.range (pt S' s Z ι hι hfl hfp).1.base ⊆ (U : Set Hilb) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
                (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                  (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
                Pℚ.eval (d : ℚ))) := by
  have hP := fun P : Polynomial ℚ =>
    AlgebraicGeometry.exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPolynomial_eq_of_closedImmersionBySections
      S f 𝓛X hX₁ hX₂ P
  choose C πC ptC hC using hP
  obtain ⟨pt, hnat, hconst⟩ := AlgebraicGeometry.exists_pt_sigma_nat_and_eq_comp_sigmaInj_of_forall_represents_hilbertPolynomial_eq S f 𝓛X hX₁ hX₂ C πC ptC (fun P => (hC P).1)
  obtain ⟨hsurj, hinj, hsep, hlfp, hpieces⟩ := AlgebraicGeometry.surj_inj_isSeparated_pieces_sigmaDesc_of_forall_represents_hilbertPolynomial_eq_of_nat_of_eq_comp_sigmaInj S f 𝓛X hX₁ hX₂ C πC ptC
    (fun P => (hC P).1) (fun P => (hC P).2.1) (fun P => (hC P).2.2.1) (fun P => (hC P).2.2.2.1)
    (fun P => (hC P).2.2.2.2) pt hnat hconst
  exact ⟨∐ C, Sigma.desc πC, pt, hnat, hsurj, hinj, hsep, hlfp, hpieces⟩
end S_AlgebraicGeometry_exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPieces_of_closedImmersionBySections
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open MonoidalCategory

theorem AlgebraicGeometry.exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPieces_of_closedImmersionBySections
    (S : Type) [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    [Flat f] [LocallyOfFinitePresentation f]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f) :
    ∃ (Hilb : Scheme.{0}) (πH : Hilb ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{0}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{0}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),

          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{0}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) ∧
      IsSeparated πH ∧ LocallyOfFinitePresentation πH ∧

      (∀ Pℚ : Polynomial ℚ, ∃ U : Hilb.Opens, IsClosed (U : Set Hilb) ∧ QuasiCompact (U.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          (Set.range (pt S' s Z ι hι hfl hfp).1.base ⊆ (U : Set Hilb) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
                (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                  (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
                Pℚ.eval (d : ℚ))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPieces_of_closedImmersionBySections.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue
attribute [-instance] AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec
attribute [-simp] DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
p2m_open "CategoryTheory.MonoidalCategory"

noncomputable section

namespace MorRepAsm

variable {S : Type} [CommRing S] {X Y : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))

abbrev fW : pullback f g ⟶ Spec (CommRingCat.of S) := pullback.fst f g ≫ f

section Graph

variable {T : Scheme.{0}} (s : T ⟶ Spec (CommRingCat.of S))

def prX : pullback (fW f g) s ⟶ pullback f s :=
  pullback.map (fW f g) s f s (pullback.fst f g) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)] theorem sourceProj_fst : prX f g s ≫ pullback.fst f s = pullback.fst (fW f g) s ≫ pullback.fst f g := by
  rw [prX, pullback.lift_fst]

@[reassoc (attr := simp)] theorem sourceProj_snd : prX f g s ≫ pullback.snd f s = pullback.snd (fW f g) s := by
  rw [prX, pullback.lift_snd, Category.comp_id]

scoped instance isSeparated_prX [IsSeparated g] : IsSeparated (prX f g s) :=
  MorphismProperty.pullbackMap (P := @IsSeparated) (inferInstance : IsSeparated (pullback.fst f g))
    (inferInstance : IsSeparated (𝟙 _)) rfl (Category.id_comp s).symm

variable (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s)

def graph : pullback f s ⟶ pullback (fW f g) s :=
  pullback.lift (pullback.lift (pullback.fst f s) φ (by rw [hφ]; exact pullback.condition)) (pullback.snd f s)
    (by rw [← Category.assoc, pullback.lift_fst]; exact pullback.condition)

@[reassoc (attr := simp)] theorem graph_fst_fst : graph f g s φ hφ ≫ pullback.fst (fW f g) s ≫ pullback.fst f g = pullback.fst f s := by
  rw [graph, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]

@[reassoc (attr := simp)] theorem graph_fst_snd : graph f g s φ hφ ≫ pullback.fst (fW f g) s ≫ pullback.snd f g = φ := by
  rw [graph, ← Category.assoc, pullback.lift_fst, pullback.lift_snd]

@[reassoc (attr := simp)] theorem graph_snd : graph f g s φ hφ ≫ pullback.snd (fW f g) s = pullback.snd f s := by
  rw [graph, pullback.lift_snd]

@[reassoc (attr := simp)] theorem graph_sourceProj : graph f g s φ hφ ≫ prX f g s = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, sourceProj_fst, graph_fst_fst, Category.id_comp]
  · rw [Category.assoc, sourceProj_snd, graph_snd, Category.id_comp]

theorem isClosedImmersion_graph [IsSeparated g] : IsClosedImmersion (graph f g s φ hφ) := by
  haveI : IsClosedImmersion (graph f g s φ hφ ≫ prX f g s) := by rw [graph_sourceProj]; infer_instance
  exact IsClosedImmersion.of_comp (graph f g s φ hφ) (prX f g s)

theorem flat_graph [Flat f] : Flat (graph f g s φ hφ ≫ pullback.snd (fW f g) s) := by
  rw [graph_snd]; infer_instance

theorem lfp_graph [LocallyOfFinitePresentation f] :
    LocallyOfFinitePresentation (graph f g s φ hφ ≫ pullback.snd (fW f g) s) := by
  rw [graph_snd]; infer_instance

theorem eq_of_iso_graph {φ φ' : pullback f s ⟶ Y} {hφ : φ ≫ g = pullback.snd f s ≫ s} {hφ' : φ' ≫ g = pullback.snd f s ≫ s}
    (e : pullback f s ≅ pullback f s) (he : e.hom ≫ graph f g s φ' hφ' = graph f g s φ hφ) : φ = φ' := by
  have h1 : e.hom = 𝟙 _ := by
    have := congrArg (fun k => k ≫ prX f g s) he
    simpa only [Category.assoc, graph_sourceProj, Category.comp_id] using this
  rw [h1, Category.id_comp] at he
  rw [← graph_fst_snd f g s φ hφ, ← graph_fst_snd f g s φ' hφ', he]

theorem exists_graph_of_isIso {Z : Scheme.{0}} (ι : Z ⟶ pullback (fW f g) s) [IsIso (ι ≫ prX f g s)] :
    ∃ (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (e : Z ≅ pullback f s),
      e.hom = ι ≫ prX f g s ∧ e.hom ≫ graph f g s φ hφ = ι := by
  let e : Z ≅ pullback f s := asIso (ι ≫ prX f g s)
  have he : e.hom = ι ≫ prX f g s := rfl
  have h1 : ι ≫ pullback.snd (fW f g) s = e.hom ≫ pullback.snd f s := by
    rw [he, Category.assoc, sourceProj_snd]
  have hc : pullback.fst (fW f g) s ≫ pullback.fst f g ≫ f = pullback.snd (fW f g) s ≫ s := pullback.condition
  have hφ : (e.inv ≫ ι ≫ pullback.fst (fW f g) s ≫ pullback.snd f g) ≫ g = pullback.snd f s ≫ s := by
    simp only [Category.assoc]
    rw [← pullback.condition (f := f) (g := g), hc, ← Category.assoc ι, h1, Category.assoc, e.inv_hom_id_assoc]
  refine ⟨e.inv ≫ ι ≫ pullback.fst (fW f g) s ≫ pullback.snd f g, hφ, e, he, ?_⟩
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, graph_fst_fst]
      rw [← sourceProj_fst, ← Category.assoc, ← he]
    · simp only [Category.assoc, graph_fst_snd, Iso.hom_inv_id_assoc]
  · simp only [Category.assoc, graph_snd]
    exact h1.symm

end Graph

section BC

variable {S' S'' : Type} [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
  (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
  (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')

def bc : pullback f s'' ⟶ pullback f s :=
  pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
    (by rw [Category.assoc, hs]; exact pullback.condition)

theorem isPullback_baseChangeMap₃ : IsPullback (bc f ψ s s'' hs) (pullback.snd f s'') (pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) := by
  have big : IsPullback (bc f ψ s s'' hs ≫ pullback.fst f s) (pullback.snd f s'') f (Spec.map (CommRingCat.ofHom ψ) ≫ s) := by
    rw [bc, pullback.lift_fst, hs]; exact IsPullback.of_hasPullback f s''
  exact big.of_right (by rw [bc, pullback.lift_snd]) (IsPullback.of_hasPullback f s)

theorem graph_baseChange (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s)
    (hφ'' : (bc f ψ s s'' hs ≫ φ) ≫ g = pullback.snd f s'' ≫ s'') :
    graph f g s'' (bc f ψ s s'' hs ≫ φ) hφ'' ≫
        pullback.map (fW f g) s'' (fW f g) s (𝟙 _) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
          (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) =
      bc f ψ s s'' hs ≫ graph f g s φ hφ := by
  delta pullback.map
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
    apply pullback.hom_ext
    · simp only [Category.assoc, graph_fst_fst, bc, pullback.lift_fst]
    · simp only [Category.assoc, graph_fst_snd]
  · rw [Category.assoc, pullback.lift_snd]
    simp only [Category.assoc, graph_snd, bc, pullback.lift_snd, graph_snd_assoc]

theorem baseChangeMap_comp_over (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    (bc f ψ s s'' hs ≫ φ) ≫ g = pullback.snd f s'' ≫ s'' := by
  rw [Category.assoc, hφ, ← Category.assoc, bc, pullback.lift_snd, Category.assoc, hs]

end BC

section Main

variable [IsSeparated g] [Flat f] [LocallyOfFinitePresentation f]
  {Hilb : Scheme.{0}} (πH : Hilb ⟶ Spec (CommRingCat.of S))
  (ptH : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (Z : Scheme.{0}) (ι : Z ⟶ pullback (fW f g) s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd (fW f g) s) →
      LocallyOfFinitePresentation (ι ≫ pullback.snd (fW f g) s) → SchemeHomOver s πH)

def NatH : Prop :=
  ∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
    (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
    (Z : Scheme.{0}) (ι : Z ⟶ pullback (fW f g) s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd (fW f g) s))
    (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd (fW f g) s))
    (Z'' : Scheme.{0}) (ι'' : Z'' ⟶ pullback (fW f g) s'') (hι'' : IsClosedImmersion ι'')
    (hfl'' : Flat (ι'' ≫ pullback.snd (fW f g) s''))
    (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd (fW f g) s''))
    (e : Z'' ⟶ Z),
    IsPullback e (ι'' ≫ pullback.snd (fW f g) s'') (ι ≫ pullback.snd (fW f g) s) (Spec.map (CommRingCat.ofHom ψ)) →
    ι'' ≫ pullback.map (fW f g) s'' (fW f g) s (𝟙 _) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
        (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
    (ptH S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (ptH S' s Z ι hι hfl hfp).1

def IsPointMapSurjective : Prop :=
  ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ pullback (fW f g) s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd (fW f g) s))
      (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd (fW f g) s)),
      ptH S' s Z ι hι hfl hfp = x

def InjH : Prop :=
  ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (Z Z' : Scheme.{0}) (ι : Z ⟶ pullback (fW f g) s) (ι' : Z' ⟶ pullback (fW f g) s)
    (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
    (hfl : Flat (ι ≫ pullback.snd (fW f g) s)) (hfl' : Flat (ι' ≫ pullback.snd (fW f g) s))
    (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd (fW f g) s))
    (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd (fW f g) s)),
    ptH S' s Z ι hι hfl hfp = ptH S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι

variable {𝒵 : Scheme.{0}} (ι𝒵 : 𝒵 ⟶ pullback (fW f g) πH)

def IsUniversalSubscheme : Prop :=
  ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (Z : Scheme.{0}) (ιZ : Z ⟶ pullback (fW f g) s) (hι : IsClosedImmersion ιZ) (hfl : Flat (ιZ ≫ pullback.snd (fW f g) s))
    (hfp : LocallyOfFinitePresentation (ιZ ≫ pullback.snd (fW f g) s)),
    ∃ e : Z ⟶ 𝒵,
      IsPullback e (ιZ ≫ pullback.snd (fW f g) s) (ι𝒵 ≫ pullback.snd (fW f g) πH) (ptH S' s Z ιZ hι hfl hfp).1 ∧
      ιZ ≫ pullback.map (fW f g) s (fW f g) πH (𝟙 _) (ptH S' s Z ιZ hι hfl hfp).1 (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (ptH S' s Z ιZ hι hfl hfp).2]) = e ≫ ι𝒵

variable (U : Hilb.Opens)

def ULocus : Prop :=
  ∀ {T Z X' : Scheme.{0}} (t : T ⟶ Hilb)
    (pZ : Z ⟶ T) (eZ : Z ⟶ 𝒵) (_ : IsPullback eZ pZ (ι𝒵 ≫ pullback.snd (fW f g) πH) t)
    (qX : X' ⟶ T) (eX : X' ⟶ pullback f πH) (_ : IsPullback eX qX (pullback.snd f πH) t)
    (φ : Z ⟶ X') (_ : φ ≫ qX = pZ) (_ : φ ≫ eX = eZ ≫ (ι𝒵 ≫ prX f g πH)),
    Set.range t.base ⊆ (U : Set Hilb) ↔ IsIso φ

def mX {S' : Type} [CommRing S'] {s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver s πH) :
    pullback f s ⟶ pullback f πH :=
  pullback.map f s f πH (𝟙 X) x.1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, x.2])

theorem isPullback_sourcePointMap {S' : Type} [CommRing S'] {s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)}
    (x : SchemeHomOver s πH) : IsPullback (mX f πH x) (pullback.snd f s) (pullback.snd f πH) x.1 := by
  have big : IsPullback (mX f πH x ≫ pullback.fst f πH) (pullback.snd f s) f (x.1 ≫ πH) := by
    rw [mX, pullback.lift_fst, Category.comp_id, x.2]; exact IsPullback.of_hasPullback f s
  exact big.of_right (by rw [mX, pullback.lift_snd]) (IsPullback.of_hasPullback f πH)

theorem sourceProj_comp_sourcePointMap {S' : Type} [CommRing S'] {s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)}
    (x : SchemeHomOver s πH) :
    prX f g s ≫ mX f πH x =
      pullback.map (fW f g) s (fW f g) πH (𝟙 _) x.1 (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, x.2]) ≫ prX f g πH := by
  apply pullback.hom_ext
  · rw [Category.assoc, mX, pullback.lift_fst, ← Category.assoc, sourceProj_fst, Category.comp_id, Category.assoc, sourceProj_fst,
      ← Category.assoc, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, mX, pullback.lift_snd, ← Category.assoc, sourceProj_snd, Category.assoc, sourceProj_snd, pullback.lift_snd]

variable {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
  (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s)

def xH : SchemeHomOver s πH :=
  ptH S' s (pullback f s) (graph f g s φ hφ) (isClosedImmersion_graph f g s φ hφ) (flat_graph f g s φ hφ) (lfp_graph f g s φ hφ)

include U in
theorem range_graphPoint_subset (huniv : IsUniversalSubscheme f g πH ptH ι𝒵) (hUL : ULocus f g πH ι𝒵 U) :
    Set.range (xH f g πH ptH s φ hφ).1.base ⊆ (U : Set Hilb) := by
  obtain ⟨e, hpb, hcompat⟩ := huniv S' s (pullback f s) (graph f g s φ hφ) (isClosedImmersion_graph f g s φ hφ)
    (flat_graph f g s φ hφ) (lfp_graph f g s φ hφ)
  refine (hUL (xH f g πH ptH s φ hφ).1 _ e hpb (pullback.snd f s) (mX f πH (xH f g πH ptH s φ hφ))
    (isPullback_sourcePointMap f πH _) (graph f g s φ hφ ≫ prX f g s) ?_ ?_).mpr ?_
  · rw [Category.assoc, sourceProj_snd]
  · rw [Category.assoc, sourceProj_comp_sourcePointMap, ← Category.assoc]
    exact congrArg (fun k => k ≫ prX f g πH) hcompat
  · rw [graph_sourceProj]; infer_instance

def ptM (huniv : IsUniversalSubscheme f g πH ptH ι𝒵) (hUL : ULocus f g πH ι𝒵 U) : SchemeHomOver s (U.ι ≫ πH) :=
  ⟨IsOpenImmersion.lift U.ι (xH f g πH ptH s φ hφ).1
      (by rw [Scheme.Opens.range_ι]; exact range_graphPoint_subset f g πH ptH ι𝒵 U s φ hφ huniv hUL), by
    rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact (xH f g πH ptH s φ hφ).2⟩

theorem homPoint_comp_eq_graphPoint (huniv : IsUniversalSubscheme f g πH ptH ι𝒵) (hUL : ULocus f g πH ι𝒵 U) :
    (ptM f g πH ptH ι𝒵 U s φ hφ huniv hUL).1 ≫ U.ι = (xH f g πH ptH s φ hφ).1 :=
  IsOpenImmersion.lift_fac _ _ _

end Main

end MorRepAsm
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat.MorRepAsm"

namespace MorRepAsm

variable {S : Type} [CommRing S] {X Y : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))

section Clauses

variable [IsSeparated g] [Flat f] [LocallyOfFinitePresentation f]
  {Hilb : Scheme.{0}} (πH : Hilb ⟶ Spec (CommRingCat.of S))
  (ptH : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (Z : Scheme.{0}) (ι : Z ⟶ pullback (fW f g) s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd (fW f g) s) →
      LocallyOfFinitePresentation (ι ≫ pullback.snd (fW f g) s) → SchemeHomOver s πH)
  {𝒵 : Scheme.{0}} (ι𝒵 : 𝒵 ⟶ pullback (fW f g) πH) (U : Hilb.Opens)
  (huniv : IsUniversalSubscheme f g πH ptH ι𝒵) (hUL : ULocus f g πH ι𝒵 U)

include huniv hUL

theorem natM (hnat : NatH f g πH ptH)
    (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
    (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
    (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) :
    (ptM f g πH ptH ι𝒵 U s'' (bc f ψ s s'' hs ≫ φ) (baseChangeMap_comp_over f g ψ s s'' hs φ hφ) huniv hUL).1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ (ptM f g πH ptH ι𝒵 U s φ hφ huniv hUL).1 := by
  rw [← cancel_mono U.ι, Category.assoc, homPoint_comp_eq_graphPoint, homPoint_comp_eq_graphPoint]
  refine hnat S' S'' ψ s s'' hs (pullback f s) (graph f g s φ hφ) _ _ _ (pullback f s'') (graph f g s'' _ _) _ _ _
    (bc f ψ s s'' hs) ?_ (graph_baseChange f g ψ s s'' hs φ hφ _)
  rw [graph_snd, graph_snd]
  exact isPullback_baseChangeMap₃ f ψ s s'' hs

theorem surjM (hnat : NatH f g πH ptH) (hsurj : IsPointMapSurjective f g πH ptH)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (x : SchemeHomOver s (U.ι ≫ πH)) :
    ∃ (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s), ptM f g πH ptH ι𝒵 U s φ hφ huniv hUL = x := by
  obtain ⟨Z, ι, hι, hfl, hfp, hpt⟩ := hsurj S' s ⟨x.1 ≫ U.ι, by rw [Category.assoc]; exact x.2⟩
  obtain ⟨e, hpb, hcompat⟩ := huniv S' s Z ι hι hfl hfp

  haveI : IsIso (ι ≫ prX f g s) := by
    refine (hUL (ptH S' s Z ι hι hfl hfp).1 _ e hpb (pullback.snd f s) (mX f πH (ptH S' s Z ι hι hfl hfp))
      (isPullback_sourcePointMap f πH _) (ι ≫ prX f g s) ?_ ?_).mp ?_
    · rw [Category.assoc, sourceProj_snd]
    · rw [Category.assoc, sourceProj_comp_sourcePointMap, ← Category.assoc]
      exact congrArg (fun k => k ≫ prX f g πH) hcompat
    · rw [hpt]
      rintro _ ⟨y, rfl⟩
      rw [← Scheme.Opens.range_ι U]
      exact ⟨x.1.base y, by simp [Scheme.Hom.comp_base]⟩
  obtain ⟨φ, hφ, e₀, he₀, hge⟩ := exists_graph_of_isIso f g s ι
  refine ⟨φ, hφ, ?_⟩
  apply Subtype.ext
  rw [← cancel_mono U.ι, homPoint_comp_eq_graphPoint]

  have hid : Spec.map (CommRingCat.ofHom (RingHom.id S')) = 𝟙 _ := by
    rw [CommRingCat.ofHom_id]; exact Spec.map_id _
  have key := hnat S' S' (RingHom.id S') s s (by rw [hid, Category.id_comp])
    (pullback f s) (graph f g s φ hφ) (isClosedImmersion_graph f g s φ hφ) (flat_graph f g s φ hφ) (lfp_graph f g s φ hφ)
    Z ι hι hfl hfp e₀.hom ?_ ?_
  · rw [hid, Category.id_comp, hpt] at key
    exact key.symm
  · rw [hid]
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [Category.comp_id, graph_snd, he₀, Category.assoc, sourceProj_snd]
  · rw [← hge, Category.assoc]
    congr 1
    rw [← Category.comp_id (graph f g s φ hφ)]
    congr 1
    apply pullback.hom_ext
    · delta pullback.map; rw [pullback.lift_fst, Category.comp_id, Category.id_comp]
    · delta pullback.map; rw [pullback.lift_snd, hid, Category.comp_id, Category.id_comp]

theorem injM (hinj : InjH f g πH ptH)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (φ φ' : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s)
    (he : ptM f g πH ptH ι𝒵 U s φ hφ huniv hUL = ptM f g πH ptH ι𝒵 U s φ' hφ' huniv hUL) : φ = φ' := by
  have h1 : xH f g πH ptH s φ hφ = xH f g πH ptH s φ' hφ' := by
    apply Subtype.ext
    rw [← homPoint_comp_eq_graphPoint f g πH ptH ι𝒵 U s φ hφ huniv hUL, ← homPoint_comp_eq_graphPoint f g πH ptH ι𝒵 U s φ' hφ' huniv hUL, he]
  obtain ⟨e, he'⟩ := hinj S' s (pullback f s) (pullback f s) (graph f g s φ hφ) (graph f g s φ' hφ') _ _ _ _ _ _ h1
  exact eq_of_iso_graph f g s e he'

end Clauses
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat.MorRepAsm"

section Transport

variable {S' : Type} [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
  (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (𝓛X : X.Modules) (𝓛Y : Y.Modules)

abbrev LW : (pullback f g).Modules :=
  (Scheme.Modules.pullback (pullback.fst f g)).obj 𝓛X ⊗ (Scheme.Modules.pullback (pullback.snd f g)).obj 𝓛Y

def graphIso :
    (Scheme.Modules.pullback (graph f g s φ hφ ≫ pullback.fst (fW f g) s)).obj (LW f g 𝓛X 𝓛Y) ≅
      (Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛X ⊗ (Scheme.Modules.pullback φ).obj 𝓛Y :=
  Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    (((Scheme.Modules.pullbackComp _ _).app 𝓛X ≪≫ (Scheme.Modules.pullbackCongr (graph_fst_fst f g s φ hφ)).app 𝓛X) ⊗ᵢ
      ((Scheme.Modules.pullbackComp _ _).app 𝓛Y ≪≫ (Scheme.Modules.pullbackCongr (graph_fst_snd f g s φ hφ)).app 𝓛Y))

def powCongr {Z : Scheme.{0}} (M M' : Z.Modules) (η : M ≅ M') :
    ∀ d : ℕ, (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules) (fun _ N => N ⊗ M) d) ≅
      (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules) (fun _ N => N ⊗ M') d)
  | 0 => Iso.refl _
  | d + 1 => powCongr M M' η d ⊗ᵢ η

theorem locIsoOnBase_of_iso {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of S')) {M M' : Z.Modules} (η : M ≅ M') :
    AlgebraicGeometry.Polarisation.LocIsoOnBase q M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso η⟩⟩

theorem geomFibreH0Finrank_graph (k : Type) [Field k] (sk : S' →+* k) (d : ℕ) :
    Scheme.Modules.geomFibreH0Finrank (graph f g s φ hφ ≫ pullback.snd (fW f g) s)
        (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
          (fun _ M => M ⊗ (Scheme.Modules.pullback (graph f g s φ hφ ≫ pullback.fst (fW f g) s)).obj (LW f g 𝓛X 𝓛Y)) d) k sk =
      Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
        (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
          (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛X ⊗ (Scheme.Modules.pullback φ).obj 𝓛Y)) d) k sk := by
  rw [graph_snd]
  exact AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_eq_of_locIsoOnBase (pullback.snd f s)
    (locIsoOnBase_of_iso (pullback.snd f s) (powCongr _ _ (graphIso f g s φ hφ 𝓛X 𝓛Y) d)) k sk

end Transport
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat.MorRepAsm"

end MorRepAsm
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat.MorRepAsm"

namespace MorRepAsm

variable {S : Type} [CommRing S] {X Y : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))

section Pieces

variable [IsSeparated g] [Flat f] [LocallyOfFinitePresentation f]
  {Hilb : Scheme.{0}} (πH : Hilb ⟶ Spec (CommRingCat.of S))
  (ptH : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (Z : Scheme.{0}) (ι : Z ⟶ pullback (fW f g) s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd (fW f g) s) →
      LocallyOfFinitePresentation (ι ≫ pullback.snd (fW f g) s) → SchemeHomOver s πH)
  {𝒵 : Scheme.{0}} (ι𝒵 : 𝒵 ⟶ pullback (fW f g) πH) (U : Hilb.Opens)
  (huniv : IsUniversalSubscheme f g πH ptH ι𝒵) (hUL : ULocus f g πH ι𝒵 U) (𝓛X : X.Modules) (𝓛Y : Y.Modules)

include huniv hUL

theorem piecesM [QuasiCompact U.ι]
    (hpieces : ∀ Pℚ : Polynomial ℚ, ∃ P : Hilb.Opens, IsClosed (P : Set Hilb) ∧ QuasiCompact (P.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z : Scheme.{0}) (ι : Z ⟶ pullback (fW f g) s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd (fW f g) s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd (fW f g) s)),
          (Set.range (ptH S' s Z ι hι hfl hfp).1.base ⊆ (P : Set Hilb) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd (fW f g) s)
                (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
                  (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst (fW f g) s)).obj (LW f g 𝓛X 𝓛Y)) d) k sk : ℕ) : ℚ) =
                Pℚ.eval (d : ℚ)))
    (Pℚ : Polynomial ℚ) :
    ∃ V : (U : Scheme.{0}).Opens, IsClosed (V : Set (U : Scheme.{0})) ∧ QuasiCompact (V.ι ≫ U.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          (Set.range (ptM f g πH ptH ι𝒵 U s φ hφ huniv hUL).1.base ⊆ (V : Set (U : Scheme.{0})) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
                (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
                  (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛X ⊗ (Scheme.Modules.pullback φ).obj 𝓛Y)) d) k sk : ℕ) : ℚ) = Pℚ.eval (d : ℚ)) := by
  obtain ⟨P, hPc, hPqc, hP⟩ := hpieces Pℚ
  refine ⟨U.ι ⁻¹ᵁ P, hPc.preimage U.ι.continuous, ?_, ?_⟩
  · haveI := hPqc
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    infer_instance
  · intro S' _ s φ hφ
    have hP' := hP S' s (pullback f s) (graph f g s φ hφ) (isClosedImmersion_graph f g s φ hφ) (flat_graph f g s φ hφ)
      (lfp_graph f g s φ hφ)
    simp_rw [geomFibreH0Finrank_graph] at hP'
    have hx : (ptH S' s (pullback f s) (graph f g s φ hφ) (isClosedImmersion_graph f g s φ hφ) (flat_graph f g s φ hφ)
        (lfp_graph f g s φ hφ)).1 = (ptM f g πH ptH ι𝒵 U s φ hφ huniv hUL).1 ≫ U.ι :=
      (homPoint_comp_eq_graphPoint f g πH ptH ι𝒵 U s φ hφ huniv hUL).symm
    rw [hx] at hP'
    rw [← hP']
    constructor
    · rintro h _ ⟨y, rfl⟩
      have hy := h ⟨y, rfl⟩
      simpa using hy
    · rintro h _ ⟨y, rfl⟩
      have hy := h ⟨y, rfl⟩
      simpa using hy

end Pieces
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat.MorRepAsm"

end MorRepAsm
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat.MorRepAsm"

open MorRepAsm in
theorem solution
    (S : Type) [CommRing S] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated g] [Flat g] [LocallyOfFinitePresentation g]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (𝓛Y : Y.Modules) (hY₁ : Scheme.Modules.IsInvertible 𝓛Y) (hY₂ : Scheme.Modules.ClosedImmersionBySections 𝓛Y g) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ Y), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πH),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s), pt S' s φ hφ = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ φ' : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ') ∧
      IsSeparated πH ∧ LocallyOfFinitePresentation πH ∧

      (∀ Pℚ : Polynomial ℚ, ∃ U : H.Opens, IsClosed (U : Set H) ∧ QuasiCompact (U.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          (Set.range (pt S' s φ hφ).1.base ⊆ (U : Set H) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
                (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
                  (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛X ⊗ (Scheme.Modules.pullback φ).obj 𝓛Y)) d) k sk : ℕ) : ℚ) = Pℚ.eval (d : ℚ))) := by

  haveI : IsProper g := by
    obtain ⟨N, 𝔓, hci⟩ := hY₂
    rw [← 𝔓.toProj_π]
    infer_instance

  have hWci : Scheme.Modules.ClosedImmersionBySections (LW f g 𝓛X 𝓛Y) (fW f g) :=
    AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.pullback_fst_tensor_pullback_snd f g 𝓛X hX₂ 𝓛Y hY₂
  have hWinv : Scheme.Modules.IsInvertible (LW f g 𝓛X 𝓛Y) :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2 (hX₁.pullback _) (hY₁.pullback _)

  obtain ⟨Hilb, πH, ptH, hnat, hsurj, hinj, hsep, hlfp, hpieces⟩ :=
    AlgebraicGeometry.exists_scheme_represents_flat_lfp_closedSubscheme_hilbertPieces_of_closedImmersionBySections
      S (fW f g) (LW f g 𝓛X 𝓛Y) hWinv hWci
  obtain ⟨𝒵, ι𝒵, hZci, hZfl, hZlfp, huniv⟩ :=
    AlgebraicGeometry.exists_closedSubscheme_pullback_flat_forall_isPullback_of_forall_spec_point
      S (fW f g) πH ptH hnat hsurj hinj
  haveI := hZci
  haveI := hZfl
  haveI := hZlfp
  haveI := hsep
  haveI := hlfp

  have w : (ι𝒵 ≫ prX f g πH) ≫ pullback.snd f πH = ι𝒵 ≫ pullback.snd (fW f g) πH := by rw [Category.assoc, sourceProj_snd]
  obtain ⟨U, hU, hUiso⟩ :=
    AlgebraicGeometry.exists_isOpen_mem_iff_isIso_fibre_and_isIso_restrict_of_isProper_of_isProper_of_flat
      (ι𝒵 ≫ pullback.snd (fW f g) πH) (pullback.snd f πH) (ι𝒵 ≫ prX f g πH) w
  obtain ⟨U', hU'qc, hU'⟩ :=
    AlgebraicGeometry.exists_isOpen_quasiCompact_inclusion_mem_iff_isIso_fibre_of_isProper_of_flat
      (ι𝒵 ≫ pullback.snd (fW f g) πH) (pullback.snd f πH) (ι𝒵 ≫ prX f g πH) w
  have hUU' : U = U' := TopologicalSpace.Opens.ext (Set.ext fun y => (hU y).trans (hU' y).symm)
  haveI : QuasiCompact U.ι := by rw [hUU']; exact hU'qc
  have hUL : ULocus f g πH ι𝒵 U := fun t pZ eZ h1 qX eX h2 φ h3 h4 =>
    AlgebraicGeometry.range_subset_iff_isIso_of_isPullback_of_forall_mem_iff_isIso_fibre
      (ι𝒵 ≫ pullback.snd (fW f g) πH) (pullback.snd f πH) (ι𝒵 ≫ prX f g πH) w U hU hUiso t pZ eZ h1 qX eX h2 φ h3 h4
  refine ⟨U, U.ι ≫ πH, fun S' _ s φ hφ => ptM f g πH ptH ι𝒵 U s φ hφ huniv hUL, ?_, ?_, ?_,
    inferInstance, inferInstance, ?_⟩
  · exact natM f g πH ptH ι𝒵 U huniv hUL hnat
  · exact surjM f g πH ptH ι𝒵 U huniv hUL hnat hsurj
  · intro S' _ s φ φ' hφ hφ' he
    exact injM f g πH ptH ι𝒵 U huniv hUL hinj S' s φ φ' hφ hφ' he
  · exact piecesM f g πH ptH ι𝒵 U huniv hUL 𝓛X 𝓛Y hpieces
end
end S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA
attribute [-instance] TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.HilbertFunctor.Point.mk.injEq AlgebraicGeometry.HilbertFunctor.Point.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open MonoidalCategory

theorem AlgebraicGeometry.exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat
    (S : Type) [CommRing S] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated g] [Flat g] [LocallyOfFinitePresentation g]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (𝓛Y : Y.Modules) (hY₁ : Scheme.Modules.IsInvertible 𝓛Y) (hY₂ : Scheme.Modules.ClosedImmersionBySections 𝓛Y g) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ Y), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πH),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s), pt S' s φ hφ = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ φ' : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ') ∧
      IsSeparated πH ∧ LocallyOfFinitePresentation πH ∧

      (∀ Pℚ : Polynomial ℚ, ∃ U : H.Opens, IsClosed (U : Set H) ∧ QuasiCompact (U.ι ≫ πH) ∧
        ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
          (Set.range (pt S' s φ hφ).1.base ⊆ (U : Set H) ↔
            ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
              ((Scheme.Modules.geomFibreH0Finrank (pullback.snd f s)
                (Nat.rec (motive := fun _ => (pullback f s).Modules) (𝟙_ (pullback f s).Modules)
                  (fun _ M => M ⊗ ((Scheme.Modules.pullback (pullback.fst f s)).obj 𝓛X ⊗ (Scheme.Modules.pullback φ).obj 𝓛Y)) d) k sk : ℕ) : ℚ) = Pℚ.eval (d : ℚ))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat.solution
end
