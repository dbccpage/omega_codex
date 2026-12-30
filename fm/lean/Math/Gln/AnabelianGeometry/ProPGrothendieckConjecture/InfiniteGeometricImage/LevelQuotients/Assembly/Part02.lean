import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part11

namespace ProPGrothendieck.IR
theorem w_z1 : Z1 := z1_of centralizerFiniteOrderOnHomology_holds (centralizerDescentStep_of hg_holds) (irreducibleLayerChain_of torsionPointsOffHypersurfaceGenerate_holds y_Y1 y_Y2 y_G3 y_G4 y_T2 (r3_of t3_holds) (smallLayersNoCommutingPowers_of_projective projectivePGroupCommutingPowers_holds))
theorem w_k6 : K6 := k6_of sk_holds finitelyFixedComplexBases_holds
namespace SingleIrreducibleLayer
theorem levelQuotients_implication_holds : ForallTranscendenceBasisSetting fun r _ _ f _ _ => r → f :=
  have sd := sd_of ProPGrothendieck.MarkedExtensions₂.L.markedExtension_head.1
  at_of_dt_inf_re largeEigenvaluesLargeMultiplier_holds (inf_of generalTorsionPointsSuffice_holds (lowWeightStableSpaceIsDirections_of_steps e0_holds (cupProductPrimitivesExist_of e0_holds) innerDerivationScalarDeformation_holds) largeEigenvaluesLargeMultiplier_holds) (re_of (genericFibreSurjective_of sc_holds) (rc_of fg_holds specializationOfConstantField_holds discHasNoDegreePCover_holds sd) (r0_of sd))
end SingleIrreducibleLayer
end ProPGrothendieck.IR
namespace ProPGrothendieck.SO.M
theorem p1_and_mw_holds : M.P1 ∧ MarkedArithmeticCurveCriterion :=
  have p1 := p1_of A.law_head.1 A.law_head.2.1 IR.levelsDetermineUnderLargerGroup_holds IR.w_z1 IR.y_IF (IR.f4_of IR.y_IF) IR.w_k6
  ⟨p1, markedArithmeticCurveCriterion_of_familyOfFiniteOrbit A.law_head.2.1 p1 IR.w_k6 IR.SingleIrreducibleLayer.levelQuotients_implication_holds (ex_of existsDeepLevels_holds levelQuotients_step_holds) (nf_of C.intersection_numbers_exist nodeGivesOrthogonalClass_holds) existsDeepLevels_holds levelQuotients_step_holds to_of
    (b0_of existsDeepLevels_holds treeOfFamily_holds edgeGroupNotDeep_holds (levelProjectionFormula_of_hypothesis levelQuotients_step_holds) (orthogonalLinesFiniteClasses_of_existsDeepLevels existsDeepLevels_holds pairingOnDouble_holds)) a1_of (a3_of (U.v1_of C.intersection_numbers_exist y_fn U.exponentFiniteWithMultiplier_holds) a2_of)⟩
end ProPGrothendieck.SO.M
