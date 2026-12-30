import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.ClosedGroupClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.ModuleData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.EigensectionsModuloCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.GradedMatrix

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
variable (p : ℕ) [Fact p.Prime]

theorem eucl_top_Mark_atEveryPrime : Mark_Cut_atEveryPrime p := eucl_Mark_atEveryPrime

theorem eucl_top_Dat_atEveryPrime : Dat_Cut_atEveryPrime p := eucl_Dat_atEveryPrime (UnconditionalSenOperator.senMatrixOnSmallerGroup_holds_atEveryPrime p)

theorem eucl_top_Gr_atEveryPrime (hL : GaussLineGradedMatrixExistsAtEveryPrime p) : Up.L0.GradedOrGrowthStatementAtEveryPrime p := eucl_Gr_atEveryPrime eucl_Mark_atEveryPrime (eucl_top_Dat_atEveryPrime p) hL

theorem eucl_top_atEveryPrime (hL : GaussLineGradedMatrixExistsAtEveryPrime p) : Up.L0.GradedOrGrowthStatementAtEveryPrime p ∧ Up.L0.ClassesOfPointAtEveryPrime p ∧ L0.CuspStatementAtEveryPrime p ∧ L0.EigensectionDictionaryAtEveryPrime p ∧
    L0.ClassesOfPointAtEveryPrime p :=
  have hE : Up.L0.MarkedGroupDataExist₂AtEveryPrime p := (UnconditionalSenOperator.b0_all_atEveryPrime p).2.2.2.2.2.2.2.2.2.2.1
  have hG := eucl_top_Gr_atEveryPrime p hL
  ⟨hG, marked_classesOfPoint_of_gradedSenMatrixExists_atEveryPrime hE hG (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds_atEveryPrime p), cuspStatement_of_gradedSenMatrixExists_atEveryPrime hE hG (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds_atEveryPrime p), eigensectionDictionary_of_gradedSenMatrixExists_atEveryPrime hE hG (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds_atEveryPrime p),
    classesOfPoint_of_gradedSenMatrixExists_atEveryPrime hE hG (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds_atEveryPrime p)⟩

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
