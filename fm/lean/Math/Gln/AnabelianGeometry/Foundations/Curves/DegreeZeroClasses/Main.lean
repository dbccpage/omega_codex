import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Main02
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Main03
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Perturbation
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Residue
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Rank
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.GeneralPerturbation
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.BaseCase
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.PolynomialConditionCharP
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.PolynomialCondition
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.MovingStep
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.BasePoint
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.GenusZeroCase
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.PicZeroDivisible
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

theorem sa_oOpFull : GoodDivisorSetOpen :=
  goodDivisorSetOpen_ofP (fun p k F _ _ _ _ _ hp _ _ _ K₁ _ _ _ => jFull p K₁ inferInstance inferInstance hp ‹_›)
    OOpPar_charP cramerMovingSectionCharP_holds

theorem sa_oFinFull : CommonReducedMemberExists :=
  sa_oFin_of (fun p k F _ _ _ hs => j0Full p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2)

theorem sa_oOutFull : DegreeZeroDivisorOffLocus₂ :=
  SaOOut_of goodDivisorSetsNonempty_holds (goodDivisorSetsMeet_of sa_oOpFull) sa_oFinFull sa_mOut_holds (thetaLocusProper₂_of hOut_holds)
    degreeZeroDivisorsDivisibleModPrincipal_holds

theorem sa_o2OutFull : MovingFamilyClassOffLocus :=
  SaO2Out_of goodDivisorSetsNonempty_holds (goodDivisorSetsMeet_of sa_oOpFull) sa_oFinFull sa_oOpFull
    admissibleBasePointExists_holds sa_mOut_holds (thetaLocusProper₂_of hOut_holds) degreeZeroDivisorsDivisibleModPrincipal_holds

end G
end PadicSections
