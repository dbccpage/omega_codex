import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.StepsAndIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.ClassesAndPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.EndomorphismKillingEta
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.ComponentsOfEta
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.ClusterLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.LatticeMatricesAgree


namespace AbsoluteGrothendieck.W80
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem stepProperties_holds₅_atEveryPrime : StepPropertiesAtEveryPrime p := W72.stepProperties_of_inputs_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p)

theorem commutingEndomorphismKillsPoint_holds_atEveryPrime : CommutingEndomorphismKillsPointAtEveryPrime p := Clo.commutingEndomorphismReduction_holds_atEveryPrime p (w71_Ex_atEveryPrime p) (etaExistsUnique_holds₂ p) (classesOfPoint_holds₂_atEveryPrime p) (etaBoundByIndex_holds p) (denseArithmeticFormsExist_holds p)

theorem eigensectionValueClusterLimit_holds_atEveryPrime : EigensectionValueClusterLimitAtEveryPrime p := Span.eigenbasisSplittingReduction_holds_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂_atEveryPrime p) (stepProperties_holds₅_atEveryPrime p)

theorem curveUniqueness_holds_atEveryPrime : CurveUniquenessAtEveryPrime p := Span.same_main_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂_atEveryPrime p)

theorem eigensectionValuesAtZero_holds_atEveryPrime : EigensectionValuesAtZeroAtEveryPrime p := Span.eigensectionValuesAtZero_of_hypotheses_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂_atEveryPrime p) (restrictionEquivariance_holds p)
  (etaExistsUnique_holds₂ p) GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ (higgsComponentsHolomorphic_holds p) (pureWeightJetsOnSigma_holds_atEveryPrime p) (w71_Cont p)

theorem oneStepClusters_holds₃_atEveryPrime : StepZeroStatementAtEveryPrime p := Mult.step0_main_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p)

theorem coverMultiplicityFullLattice_holds_atEveryPrime : CoverMultiplicityFullLatticeAtEveryPrime p := Mu.mult80_main_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂_atEveryPrime p) (stepProperties_holds₅_atEveryPrime p) (oneStepClusters_holds₃_atEveryPrime p)

end AbsoluteGrothendieck.W80
