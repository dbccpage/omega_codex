import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.BoundedConnection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.BoundedConnection.EigenvectorBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.WeightOneLines
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.GaussPointLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.EigenvectorExpansion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.FiniteGeneration.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
variable (p : ℕ) [Fact p.Prime]

theorem closedSurfaceClasses_S : S_Cut p := S.s_main p
theorem moduloCusps_boundedConnection_holds : RowsToColumnsTransfer p := BoundedConnection.boundedConnection_holds p
theorem closedSurfaceClasses_C3 : C3_Cut := BoundedConnection.bounded_connection_eigenbasis_holds
theorem generic_statement_holds : Gen_Cut p := LineEigenbases.torsion_point_generation_holds p
theorem stabilizer_statement_holds : Stab_Cut p := LineEigenbases.cycle_stability_holds p
theorem closedSurfaceClasses_L1 : L1_Cut p := LineEigenbases.weight_one_line_eigenbasis_holds p
theorem finitely_generated_statement_holds : Fg_Cut p := SolutionFiniteGeneration.fg_Fg p
theorem closedSurfaceClasses_E0 : HolomorphicEigenvectorExpansion p := EigenvectorExpansion.eigenvectorExpansionOfFiniteGeneration_holds p (finitely_generated_statement_holds p)
theorem closedSurfaceClasses_E1 : E1_Cut p := RadialSplitting.e1_main p
theorem moduloCusps_projectors_holds : CuspProjectorsExist p := IsGradedKernelProjector.cuspProjectorsExist_holds p
theorem bound_statement_holds : Bd_Cut p := Bd.bd_of p closedSurfaceClasses_C3
theorem moduloCusps_Ln_holds : GaussLineGradedMatrixExists p :=
  RadialSplitting.gaussLineGradedMatrixImplication_holds p (closedSurfaceClasses_L1 p) (stabilizer_statement_holds p) (closedSurfaceClasses_S p) (moduloCusps_boundedConnection_holds p) (closedSurfaceClasses_E0 p) (closedSurfaceClasses_E1 p) (moduloCusps_projectors_holds p)
theorem marking_statement_holds : Mark_Cut p := by apply CuspClasses₃.eucl_top_Mark
theorem data_statement_holds : Dat_Cut p := by apply CuspClasses₃.eucl_top_Dat
theorem up_existence_statement_holds : Up.L0.MarkedGroupDataExist₂ p := UnconditionalSenOperator.b0_upEx p
theorem closedSurfaceClasses_Ex (h : L0.ClosedGroupStatement p) : L0.ClosedGroupDataExist₂ p := UnconditionalSenOperator.b0_Ex h
theorem oneCuspOpenSubgroup_of_oneCuspSectionProperties (h : L0.ClosedGroupStatement p) : L0.OneCaseStatement p := UnconditionalSenOperator.b0_One h
theorem classesOfPoint_and_cuspStatement_and_dictionary : Up.L0.GradedOrGrowthStatement p ∧ Up.L0.ClassesOfPoint p ∧ L0.CuspStatement p ∧ L0.EigensectionDictionary p ∧ L0.ClassesOfPoint p := by
  apply CuspClasses₃.eucl_top; exact moduloCusps_Ln_holds p
theorem up_gradedSenMatrixExists_holds : Up.L0.GradedOrGrowthStatement p := (classesOfPoint_and_cuspStatement_and_dictionary p).1
theorem up_classesOfPoint_holds : Up.L0.ClassesOfPoint p := (classesOfPoint_and_cuspStatement_and_dictionary p).2.1
theorem cuspStatement_holds₃ : L0.CuspStatement p := (classesOfPoint_and_cuspStatement_and_dictionary p).2.2.1
theorem eigensectionDictionary_holds : L0.EigensectionDictionary p := (classesOfPoint_and_cuspStatement_and_dictionary p).2.2.2.1
theorem classesOfPoint_holds : L0.ClassesOfPoint p := (classesOfPoint_and_cuspStatement_and_dictionary p).2.2.2.2

end AbsoluteGrothendieck.ClosedSurfaceClasses
