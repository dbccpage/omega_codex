import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.ClassTheorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.GaussPointLine
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.WeightOneLines
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.CyclePolynomialOperators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
variable (p : ℕ) [Fact p.Prime]

theorem closedSurfaceClasses_S_atEveryPrime : S_Cut_atEveryPrime p := S.s_main_atEveryPrime p

theorem generic_statement_holds_atEveryPrime : Gen_Cut_atEveryPrime p := LineEigenbases.torsion_point_generation_holds_atEveryPrime p

theorem stabilizer_statement_holds_atEveryPrime : Stab_Cut_atEveryPrime p := LineEigenbases.cycle_stability_holds_atEveryPrime p

theorem closedSurfaceClasses_L1_atEveryPrime : L1_Cut_atEveryPrime p := LineEigenbases.weight_one_line_eigenbasis_holds_atEveryPrime p

theorem moduloCusps_projectors_holds_atEveryPrime : CuspProjectorsExistAtEveryPrime p := IsGradedKernelProjector.cuspProjectorsExist_holds_atEveryPrime p

theorem moduloCusps_Ln_holds_atEveryPrime : GaussLineGradedMatrixExistsAtEveryPrime p :=
  RadialSplitting.gaussLineGradedMatrixImplication_holds_atEveryPrime p (closedSurfaceClasses_L1_atEveryPrime p) (stabilizer_statement_holds_atEveryPrime p) (closedSurfaceClasses_S_atEveryPrime p) (moduloCusps_boundedConnection_holds p) (closedSurfaceClasses_E0 p) (closedSurfaceClasses_E1 p) (moduloCusps_projectors_holds_atEveryPrime p)

theorem marking_statement_holds_atEveryPrime : Mark_Cut_atEveryPrime p := by apply CuspClasses₃.eucl_top_Mark_atEveryPrime

theorem data_statement_holds_atEveryPrime : Dat_Cut_atEveryPrime p := by apply CuspClasses₃.eucl_top_Dat_atEveryPrime

theorem up_existence_statement_holds_atEveryPrime : Up.L0.MarkedGroupDataExist₂AtEveryPrime p := UnconditionalSenOperator.b0_upEx_atEveryPrime p

theorem closedSurfaceClasses_Ex_atEveryPrime (h : L0.ClosedGroupStatementAtEveryPrime p) : L0.ClosedGroupDataExist₂AtEveryPrime p := UnconditionalSenOperator.b0_Ex_atEveryPrime h

theorem oneCuspOpenSubgroup_of_oneCuspSectionProperties_atEveryPrime (h : L0.ClosedGroupStatementAtEveryPrime p) : L0.OneCaseStatementAtEveryPrime p := UnconditionalSenOperator.b0_One_atEveryPrime h

theorem classesOfPoint_and_cuspStatement_and_dictionary_atEveryPrime : Up.L0.GradedOrGrowthStatementAtEveryPrime p ∧ Up.L0.ClassesOfPointAtEveryPrime p ∧ L0.CuspStatementAtEveryPrime p ∧ L0.EigensectionDictionaryAtEveryPrime p ∧ L0.ClassesOfPointAtEveryPrime p := by
  apply CuspClasses₃.eucl_top_atEveryPrime; exact moduloCusps_Ln_holds_atEveryPrime p

theorem up_gradedSenMatrixExists_holds_atEveryPrime : Up.L0.GradedOrGrowthStatementAtEveryPrime p := (classesOfPoint_and_cuspStatement_and_dictionary_atEveryPrime p).1

theorem up_classesOfPoint_holds_atEveryPrime : Up.L0.ClassesOfPointAtEveryPrime p := (classesOfPoint_and_cuspStatement_and_dictionary_atEveryPrime p).2.1

theorem cuspStatement_holds₃_atEveryPrime : L0.CuspStatementAtEveryPrime p := (classesOfPoint_and_cuspStatement_and_dictionary_atEveryPrime p).2.2.1

theorem eigensectionDictionary_holds_atEveryPrime : L0.EigensectionDictionaryAtEveryPrime p := (classesOfPoint_and_cuspStatement_and_dictionary_atEveryPrime p).2.2.2.1

theorem classesOfPoint_holds_atEveryPrime : L0.ClassesOfPointAtEveryPrime p := (classesOfPoint_and_cuspStatement_and_dictionary_atEveryPrime p).2.2.2.2

end AbsoluteGrothendieck.ClosedSurfaceClasses
