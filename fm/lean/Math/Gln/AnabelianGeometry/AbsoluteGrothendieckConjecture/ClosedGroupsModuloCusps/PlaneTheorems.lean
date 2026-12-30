import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.ClassTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClosedGroupStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.SplittingTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
variable (p : ℕ) [Fact p.Prime]

theorem unconditionalSenOperator_statements : UnconditionalSenOperator.SenEigenvalueOnJetsAtOne p ∧ UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwist p ∧ UnconditionalSenOperator.Sec0 p ∧ UnconditionalSenOperator.SenSectionChangeOnKoszulVectors p ∧ UnconditionalSenOperator.EquivariantMapCommutesSenOperator p ∧ UnconditionalSenOperator.SenOperatorOnJetEigenvectors p ∧ UnconditionalSenOperator.SenMatrixOnSmallerGroup p ∧ UnconditionalSenOperator.SenMatrixExists₃ p :=
  ⟨UnconditionalSenOperator.senEigenvalueOnJetsAtOne_holds p, UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p, UnconditionalSenOperator.senSectionChange_holds p, UnconditionalSenOperator.senSectionChangeOnKoszulVectors_holds p, UnconditionalSenOperator.equivariantMapCommutesSenOperator_holds p, UnconditionalSenOperator.senOperatorOnJetEigenvectors_holds p, UnconditionalSenOperator.senMatrixOnSmallerGroup_holds p, UnconditionalSenOperator.senMatrixExists_holds p⟩
theorem comparison_holds : Cmp_Cut p := GradedMatrixComparison.cm_main p
theorem up_kernelClassesInvariant_holds : Up.L0.KernelClassesInvariant p :=
  EigensectionInduction.kernelClassesInvariant_of_gradedSenMatrixExists p (up_existence_statement_holds p) (up_gradedSenMatrixExists_holds p) (up_classesOfPoint_holds p) (marking_statement_holds p) (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p)
theorem kernelClassesInvariant_holds₂ : L0.KernelClassesInvariant p :=
  EigensectionInduction.kernelClassesInvariant_of_eig0 p (up_existence_statement_holds p) (up_gradedSenMatrixExists_holds p) (up_classesOfPoint_holds p) (marking_statement_holds p) (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p)
theorem oneStepClusters_holds : EigensectionInduction.StepZeroStatement p := EigensectionInduction.oneStepClusters_of_hypotheses p (up_existence_statement_holds p) (up_gradedSenMatrixExists_holds p) (up_classesOfPoint_holds p) (marking_statement_holds p)
  (data_statement_holds p) (comparison_holds p) (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p)
theorem stepProperties_holds₃ : L0.StepProperties p := EigensectionInduction.closed_group_step p (up_existence_statement_holds p) (up_gradedSenMatrixExists_holds p) (up_classesOfPoint_holds p) (marking_statement_holds p)
  (data_statement_holds p) (comparison_holds p) (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p) (classesOfPoint_holds p) (cuspStatement_holds₃ p) (eigensectionDictionary_holds p)
theorem translate_classes_holds : Up.L0.TranslatesHaveSameClasses p := by
  apply EigensectionInduction.classes_on_translates_eq
  exacts [up_existence_statement_holds p, up_gradedSenMatrixExists_holds p, marking_statement_holds p, data_statement_holds p, comparison_holds p, UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p]
theorem plane_skew_saturation_holds : SkewMatrixWedgeFactorization p := SkewSaturation.skew_saturation_holds p
theorem pole_statement_holds : Pole_Cut p := NoPoleWeightFiltration.no_pole_holds p
theorem plane_action_statement_holds : PlaneSmallPolynomialBound p := SmallPolynomials.pa2_main p (closedSurfaceClasses_L1 p) (closedSurfaceClasses_S p) (moduloCusps_boundedConnection_holds p)
theorem moduloCusps_planeSplitting_holds : Up.ConstantClassPlane.PlaneSplittingModCuspVector p := PlaneSplitting.planeSplittingImplication_holds p (data_statement_holds p) (generic_statement_holds p) (closedSurfaceClasses_L1 p) (closedSurfaceClasses_S p) (moduloCusps_boundedConnection_holds p)
  (closedSurfaceClasses_E0 p) (moduloCusps_Ln_holds p) (bound_statement_holds p)

end AbsoluteGrothendieck.ClosedSurfaceClasses
