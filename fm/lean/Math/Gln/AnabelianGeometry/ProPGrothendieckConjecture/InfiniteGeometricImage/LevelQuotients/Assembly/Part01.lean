import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DeepSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.PairingVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Carry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.NodeOrthogonalClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.OrthogonalityAscent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.MarkStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Transfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.FamilyTree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.TorsionInMarks

namespace ProPGrothendieck.SO.M
theorem nodeGivesOrthogonalClass_holds : ProPGrothendieck.SO.U.NodeGivesOrthogonalClass :=
  have ks := VirtuallySolubleAction.saturatedFamilies_of_boundedRingNoetherianFactorial VirtuallySolubleAction.boundedRingNoetherianFactorial_holds VirtuallySolubleAction.primitivesFromValuesAndPairing_holds
  have ie := VirtuallySolubleAction.ranksWithAlgebraicConstants_of_hilbertFunction fixedPoints_soluble_action_statement VirtuallySolubleAction.hf_holds
  have H : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ U.DualsAreNorms := ⟨VirtuallySolubleAction.sectionsFoxVectorsFibres_holds, VirtuallySolubleAction.primitivesFromValuesAndPairing_holds, ks, fixedPoints_soluble_action_statement, VirtuallySolubleAction.risingFamiliesPersist_of_ranks fixedPoints_soluble_action_statement ie, U.dualsAreNorms_holds⟩
  have k0 := U.k0_of H
  have v1 := U.v1_of C.intersection_numbers_exist y_fn U.exponentFiniteWithMultiplier_holds
  have v2 := U.v2_of H k0 v1
  have v3 := U.v3_of C.intersection_numbers_exist H k0 v1 v2
  have v4 := U.v4_of H k0 v1 v2 v3 ie
  have e4 := U.e4_of H k0 v1 v2 v3 v4
  have df := U.df_of C.intersection_numbers_exist v3
  have g1 := U.g1_of VirtuallySolubleAction.primitivesFromValuesAndPairing_holds ks k0 e4 df U.on_holds
  have g2 := U.g2_of VirtuallySolubleAction.primitivesFromValuesAndPairing_holds ks k0 e4 df U.on_holds
  ProPGrothendieck.SO.U.nodeGivesOrthogonalClass_of_steps C.intersection_numbers_exist v1 v3 v4 (U.x0_of H k0 v4) (U.e1_main k0 v3 v4) e4 (U.e5_of H k0 v3 v4 e4 g1 g2) g1 g2 (VirtuallySolubleAction.ni_of_ks ks) (ProPGrothendieck.VirtuallySolubleAction.levelFamilyChain_of_cyclicCoveringFixedClasses fixedPoints_soluble_action_statement VirtuallySolubleAction.cyclicCoveringFixedClasses_holds) ks
theorem mk_head : MarkedPointsCurveCriterion := mk_of lp_cor.2 (nf_of C.intersection_numbers_exist nodeGivesOrthogonalClass_holds) existsDeepLevels_holds levelQuotients_step_holds to_of (b0_of existsDeepLevels_holds treeOfFamily_holds edgeGroupNotDeep_holds (levelProjectionFormula_of_hypothesis levelQuotients_step_holds) (orthogonalLinesFiniteClasses_of_existsDeepLevels existsDeepLevels_holds pairingOnDouble_holds))
end ProPGrothendieck.SO.M
