import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenOperatorStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
open AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
variable (p : ℕ) [Fact p.Prime]

structure SenOperatorHypothesesAtEveryPrime : Prop where
  jet : SenEigenvalueOnJetsAtOneAtEveryPrime p
  eig : SenEigenvalueOfCoboundaryTwistAtEveryPrime p
  sec : SenSectionChangeOnKernelAtEveryPrime p
  secA : SenSectionChangeOnKoszulVectorsAtEveryPrime p
  dh : EquivariantMapCommutesSenOperatorAtEveryPrime p
  tj : SenOperatorOnJetEigenvectorsAtEveryPrime p
  sen : SenMatrixOnSmallerGroupAtEveryPrime p
  o1 : SenMatrixExists₃AtEveryPrime p
  uniq : SenMatrixDependsOnGermAtEveryPrime p

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
