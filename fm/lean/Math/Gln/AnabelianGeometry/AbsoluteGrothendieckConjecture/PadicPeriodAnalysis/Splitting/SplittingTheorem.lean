import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SplittingFromProjectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Assembly.FromShiftBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Assembly.FromCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.RankInduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DescentStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SplittingByClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SeveralSummands
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DescentDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Assembly.FromRadiusChange

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split

theorem classSplittingTheorem_of2 (hCP : charPolyBoundTheorem) (hL : splittingInduction) (hP : classProjectorsPolynomialLimit) : classSplittingTheorem :=
  classSplittingTheorem_of hCP hL (classSplittingOfPieces_of hP)

theorem classSplittingTheorem_of3 (hCD : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charpolyApproxCompatibleRadii) (hT : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.actionShiftNormBound) (hL : splittingInduction)
    (hP : classProjectorsPolynomialLimit) : classSplittingTheorem :=
  classSplittingTheorem_of2 (AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charPolyBoundTheorem_of_approx_of_shiftBound hCD hT) hL hP

theorem classSplittingTheorem_of4 (hCD : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charpolyApproxCompatibleRadii) (hT : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.actionShiftNormBound) (hS : splittingDescentStep)
    (hP : classProjectorsPolynomialLimit) : classSplittingTheorem :=
  classSplittingTheorem_of3 hCD hT (splittingInduction_of hS) hP

theorem classSplittingTheorem_of5 (hCP : charPolyBoundTheorem) (hS : splittingDescentStep) (hP : classProjectorsPolynomialLimit) : classSplittingTheorem :=
  classSplittingTheorem_of2 hCP (splittingInduction_of hS) hP

theorem classSplittingTheorem_of6 (hCD : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charpolyApproxCompatibleRadii) (hS : splittingDescentStep) (hP : classProjectorsPolynomialLimit) :
    classSplittingTheorem :=
  classSplittingTheorem_of5 (AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charPolyBoundTheorem_of_charpolyApprox hCD) hS hP

theorem classSplittingTheorem_of7 (hCD : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charpolyApproxCompatibleRadii) (hSD : descentStepDecomposition) (hSP : descentTwoPiecesCase)
    (hP : classProjectorsPolynomialLimit) : classSplittingTheorem :=
  classSplittingTheorem_of6 hCD (splittingDescentStep_of hSD hSP) hP


theorem classSplittingTheorem_of8 (hCD : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charpolyApproxCompatibleRadii) (hSD : descentStepDecomposition) (hSP : descentTwoPiecesCase) :
    classSplittingTheorem :=
  classSplittingTheorem_of7 hCD hSD hSP classProjectorsPolynomialLimit_thm


theorem classSplittingTheorem_of9 (hCD : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charpolyApproxCompatibleRadii) (hSD : descentStepDecomposition) : classSplittingTheorem :=
  classSplittingTheorem_of8 hCD hSD descentTwoPiecesCase_thm


theorem classSplittingTheorem_of_charpolyApprox (hCD : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charpolyApproxCompatibleRadii) : classSplittingTheorem :=
  classSplittingTheorem_of9 hCD descentStepDecomposition_thm

theorem classSplittingTheorem_of_charPolyBoundTheorem (hCP : charPolyBoundTheorem) : classSplittingTheorem :=
  classSplittingTheorem_of5 hCP (splittingDescentStep_of descentStepDecomposition_thm descentTwoPiecesCase_thm)
    classProjectorsPolynomialLimit_thm


theorem classSplittingTheorem_final (hdp : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.stableBasisPairRadiusChange) : classSplittingTheorem :=
  classSplittingTheorem_of_charPolyBoundTheorem (AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charPolyBoundTheorem_of_stableBasisPairRadiusChange hdp)

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
