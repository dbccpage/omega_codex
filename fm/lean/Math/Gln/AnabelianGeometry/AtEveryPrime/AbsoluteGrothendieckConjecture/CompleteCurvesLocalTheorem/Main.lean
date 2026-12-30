import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneJets.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FormLeibnizRule.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneDuality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenMatrixAtOrigin.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.MarkedCuspVector.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.StepExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.TransportClusters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelationStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClassesAtPoint.ClassCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LocalTheoremGenusZero

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0
variable (p : ℕ) [Fact p.Prime]

structure InAtEveryPrime : Prop where
  ex : ClosedGroupDataExist₂AtEveryPrime p
  cl : ClassesOfPointAtEveryPrime p
  cu : CuspStatementAtEveryPrime p
  iso : KernelClassesInvariantAtEveryPrime p
  step : StepPropertiesAtEveryPrime p
  one : OneCaseStatementAtEveryPrime p
  dict : EigensectionDictionaryAtEveryPrime p
  uex : ClosedSurfaceClasses.Up.L0.MarkedGroupDataExist₂AtEveryPrime p
  upper_classesOfPoint : ClosedSurfaceClasses.Up.L0.ClassesOfPointAtEveryPrime p
  kernelClassesInvariantGenusZero : ClosedSurfaceClasses.Up.L0.KernelClassesInvariantAtEveryPrime p
  gr : ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatementAtEveryPrime p
  uu : ClosedSurfaceClasses.Up.L0.TranslatesHaveSameClassesAtEveryPrime p
  lg : ClosedSurfaceClasses.Up.ConstantClassPlane.PlaneSplittingModCuspVectorAtEveryPrime p

theorem completeCurves_lagrangianKernel_holds_atEveryPrime : LagrangianKernel.kernelIsLagrangianAtEveryPrime p := LagrangianKernel.lagrangianKernel_holds_atEveryPrime p

theorem dualityThetaCompatibility_holds₃_atEveryPrime : ClosedSurfaceClasses.Up.L0.DualityThetaCompatibilityAtEveryPrime p := FormLeibnizRule₂.dualityThetaCompatibility_holds₂_atEveryPrime p

theorem completeCurveLocalTheorem₂_Form_atEveryPrime : OneCuspConstantClasses.Form_Cut_atEveryPrime p := Du.plane_form_of_dualityThetaCompatibility_atEveryPrime p (dualityThetaCompatibility_holds₃_atEveryPrime p)

theorem completeCurveLocalTheorem₂_Org_atEveryPrime : OneCuspConstantClasses.Org_Cut_atEveryPrime p := Og.senMatrixAtOrigin_of_senOperatorHypotheses_atEveryPrime p (senOperatorHypotheses_holds_atEveryPrime p)
variable {p} (h : InAtEveryPrime p)
include h

theorem completeCurveLocalTheorem₂_Om_atEveryPrime : OneCuspConstantClasses.CuspVectorLinearTermPairingAtEveryPrime p := MarkedCuspVector.markedCuspVector_of_cuspStatement_atEveryPrime p h.ex h.cu

theorem completeCurveLocalTheorem₂_Jets_atEveryPrime : OneCuspConstantClasses.Jets_Cut_atEveryPrime p := PlaneJets.planeJets_of_cuspStatement_atEveryPrime p h.cu

theorem completeCurveLocalTheorem₂_TR_atEveryPrime : TransportPreservesMultiplicityAtEveryPrime p := Tr.transportPreservesMultiplicity_holds₄_atEveryPrime h.ex h.cl h.cu h.gr

theorem completeCurveLocalTheorem₂_TRK_atEveryPrime : TransportMatrixModCuspsAtEveryPrime p := Tr.transportMatrixModCusps_holds₃_atEveryPrime h.ex h.cl h.cu h.gr

theorem completeCurveLocalTheorem₂_Pair_atEveryPrime : TransportsAndPairsExistAtEveryPrime p :=
  TransportRankOne.Pair.pairSymmetries_holds_atEveryPrime p h.ex (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) h.cl h.step AbsoluteGrothendieck.GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂_atEveryPrime (completeCurveLocalTheorem₂_TR_atEveryPrime h)

theorem completeCurveLocalTheorem₂_StepEx_atEveryPrime : StepsExistAtEveryPrime p := W72.stepsExist_of_transportsAndPairsExist₂_atEveryPrime p h.ex (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (completeCurveLocalTheorem₂_Pair_atEveryPrime h)

theorem completeCurveLocalTheorem₂_HI_atEveryPrime : OldEtaComponentsGrowthBoundAtEveryPrime p := Q.PointsSpecialisationsForms.ClassCocycleApproximation.etaComponentsGrowthBound_of_extensionBound₂_atEveryPrime
  ⟨h.ex, W71.etaExistsUnique_holds₂ p, W71.etaEmbeddingNaturality_holds p, W71.etaBoundByIndex_holds p, W71.discFunctionProperties_holds₃ p, W71.functionsDirectSumDecomposition_holds p, W71.restrictionToSigmaRingHom_holds p, h.cl⟩ h.step
  (AbsoluteGrothendieck.L0.l0_parts_atEveryPrime p).towerOfLevels_hypotheses_hold.x2

theorem completeCurveLocalTheorem₂_One_atEveryPrime : OneCuspConstantClasses.One_Cut_atEveryPrime p := OneCuspConstantClasses.oneCusp_of_constantClassHypotheses_atEveryPrime
  ⟨h.cl, h.cu, h.dict, h.uex, h.upper_classesOfPoint, h.gr, h.lg, completeCurveLocalTheorem₂_Form_atEveryPrime p, completeCurveLocalTheorem₂_Om_atEveryPrime h, completeCurveLocalTheorem₂_Org_atEveryPrime p, completeCurveLocalTheorem₂_Jets_atEveryPrime h⟩ (completeCurves_lagrangianKernel_holds_atEveryPrime p)

theorem completeCurveLocalTheorem₂_NC_atEveryPrime : FamilyContainsLevelAtEveryPrime p :=
  OneCuspConstantClasses.familyContainsLevel_of_oneCusp_atEveryPrime h.ex h.cl h.one (completeCurveLocalTheorem₂_Pair_atEveryPrime h) (completeCurveLocalTheorem₂_TR_atEveryPrime h) (completeCurveLocalTheorem₂_TRK_atEveryPrime h) h.step (completeCurveLocalTheorem₂_One_atEveryPrime h)

theorem completeCurveLocalTheorem₂_Inp_atEveryPrime : Q.ClassHypotheses₂AtEveryPrime p :=
  { ex := h.ex, cl := h.cl, cu := h.cu, iso := h.iso, stepEx := completeCurveLocalTheorem₂_StepEx_atEveryPrime h, step := h.step, nc := completeCurveLocalTheorem₂_NC_atEveryPrime h
    tr := completeCurveLocalTheorem₂_TR_atEveryPrime h, pair := completeCurveLocalTheorem₂_Pair_atEveryPrime h, hi := completeCurveLocalTheorem₂_HI_atEveryPrime h, uex := h.uex, upper_classesOfPoint := h.upper_classesOfPoint, gr := h.gr, uu := h.uu
    dict := h.dict, kernelClassesInvariant₂ := h.kernelClassesInvariantGenusZero, b0 := senOperatorHypotheses_holds_atEveryPrime p }

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
