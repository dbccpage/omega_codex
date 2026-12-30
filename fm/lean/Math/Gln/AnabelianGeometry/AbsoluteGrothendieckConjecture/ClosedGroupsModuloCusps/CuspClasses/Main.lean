import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.ModuleData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.GradedMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.ClosedGroupClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.EigensectionsModuloCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
variable (p : ℕ) [Fact p.Prime]

theorem eucl_top_Mark : Mark_Cut p := eucl_Mark
theorem eucl_top_Dat : Dat_Cut p := eucl_Dat (UnconditionalSenOperator.senMatrixOnSmallerGroup_holds p)
theorem eucl_top_Gr (hL : GaussLineGradedMatrixExists p) : Up.L0.GradedOrGrowthStatement p := eucl_Gr eucl_Mark (eucl_top_Dat p) hL
theorem eucl_top (hL : GaussLineGradedMatrixExists p) : Up.L0.GradedOrGrowthStatement p ∧ Up.L0.ClassesOfPoint p ∧ L0.CuspStatement p ∧ L0.EigensectionDictionary p ∧
    L0.ClassesOfPoint p :=
  have hE : Up.L0.MarkedGroupDataExist₂ p := (UnconditionalSenOperator.b0_all p).2.2.2.2.2.2.2.2.2.2.1
  have hG := eucl_top_Gr p hL
  ⟨hG, marked_classesOfPoint_of_gradedSenMatrixExists hE hG (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p), cuspStatement_of_gradedSenMatrixExists hE hG (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p), eigensectionDictionary_of_gradedSenMatrixExists hE hG (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p),
    classesOfPoint_of_gradedSenMatrixExists hE hG (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p)⟩

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
