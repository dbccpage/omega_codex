import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.SectionChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Existence

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
variable (p : ℕ) [Fact p.Prime]

theorem b0_all : SenEigenvalueOnJetsAtOne p ∧ SenEigenvalueOfCoboundaryTwist p ∧ Sec0 p ∧ SenSectionChangeOnKoszulVectors p ∧ EquivariantMapCommutesSenOperator p ∧ SenOperatorOnJetEigenvectors p ∧ JetsOfFunctions p ∧ SenMatrixOnSmallerGroup p ∧ SenMatrixExists₃ p ∧ SenMatrixDependsOnGerm p ∧
    AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.MarkedGroupDataExist₂ p ∧
    (AbsoluteGrothendieck.ClosedSurfaceClasses.L0.ClosedGroupStatement p → AbsoluteGrothendieck.ClosedSurfaceClasses.L0.ClosedGroupDataExist₂ p ∧ AbsoluteGrothendieck.ClosedSurfaceClasses.L0.OneCaseStatement p) :=
  ⟨senEigenvalueOnJetsAtOne_holds p, senEigenvalueOfCoboundaryTwist_holds p, senSectionChange_holds p, senSectionChangeOnKoszulVectors_holds p, equivariantMapCommutesSenOperator_holds p, senOperatorOnJetEigenvectors_holds p, jetsOfFunctions_holds p, senMatrixOnSmallerGroup_holds p, senMatrixExists_holds p, senMatrixDependsOnGerm_holds p,
    b0_upEx p, fun h => ⟨b0_Ex h, b0_One h⟩⟩

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
