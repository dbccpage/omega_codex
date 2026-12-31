import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
open AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
variable (p : ℕ) [Fact p.Prime]

structure SenOperatorHypotheses : Prop where
  jet : SenEigenvalueOnJetsAtOne p
  eig : SenEigenvalueOfCoboundaryTwist p
  sec : Sec0 p
  secA : SenSectionChangeOnKoszulVectors p
  dh : EquivariantMapCommutesSenOperator p
  tj : SenOperatorOnJetEigenvectors p
  sen : SenMatrixOnSmallerGroup p
  o1 : SenMatrixExists₃ p
  uniq : SenMatrixDependsOnGerm p

variable {p} in
theorem isFreeSenModule_of_isFreeSenModuleWith {d e R : ℕ} {act c up U T} {Q : Prop} (h : ClosedSurfaceClasses.IsFreeSenModuleWith p d e R act c up U T Q) :
    ClosedSurfaceClasses.IsFreeSenModule p d e R act c up U T := by
  obtain ⟨h1, H0, H1, n1, c', ⟨a1, a2, a3, a4, -⟩, h3⟩ := h
  exact ⟨h1, H0, H1, n1, c', ⟨a1, a2, a3, a4, trivial⟩, h3⟩

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
