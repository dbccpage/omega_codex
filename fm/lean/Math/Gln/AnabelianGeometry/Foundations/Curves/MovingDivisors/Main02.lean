import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Main
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PositiveCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.LocalParameter
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.MovingLemmaInduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.BasePoint
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.PicardDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Main
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Main02
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Main
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Cramer

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem oOpFull : MovingPointsOpenness :=
  movingPointsOpenness_ofP (fun p k F _ _ _ _ _ hp _ _ _ K₁ _ _ _ => jFull p K₁ inferInstance inferInstance hp ‹_›)
    OOpPar_charP cramerMovingSectionCharP_holds

theorem oFinFull : CommonReducedMember :=
  oFin_of (fun p k F _ _ _ hs => j0Full p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2)

theorem oOutFull : DegreeZeroDivisorOffLocus :=
  degreeZeroDivisorOffLocus_of_thetaLocusProper injectiveLociNonempty_holds (injectiveLociCommonDivisor_of oOpFull) oFinFull mOut_holds (thetaLocusProper_of hOut_holds)
    degreeZeroDivisorsDivisible_holds

theorem o2OutFull : MovingPointsCommonClass :=
  movingPointsCommonClass_of_hypotheses injectiveLociNonempty_holds (injectiveLociCommonDivisor_of oOpFull) oFinFull oOpFull
    movingPointsBasePoint_holds mOut_holds (thetaLocusProper_of hOut_holds) degreeZeroDivisorsDivisible_holds

end G
end PadicSections
