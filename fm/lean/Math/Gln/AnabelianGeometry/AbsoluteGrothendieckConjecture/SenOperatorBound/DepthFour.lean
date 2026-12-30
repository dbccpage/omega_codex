import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Bound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.CubicPart
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DegreeFour.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.PrimitiveSeriesAlgebra.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.SurfaceRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DepthFourReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.PrimitiveElements.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.LeftEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.LongDifferences
namespace AbsoluteGrothendieck.SenOperatorTraceBound
variable (p : ℕ) [Fact p.Prime]

theorem derivationOnGradedPieces_holds : DerivationOnGradedPieces p := MagnusGradedPieces.gr_gr p
theorem fallingFactorialRaisesLength₂ : FallingFactorialRaisesLength p := MagnusGradedPieces.fallingFactorialRaisesLength_holds p
theorem lengthFourPart_holds : LengthFourPart p := De.lengthFourPart_holds₂ p
theorem innerNilpotentAlgebraStep_holds₂ : AlgebraicStep p := PrimitiveSeriesAlgebra.innerNilpotentAlgebraStep_holds₃ p
theorem vertexRelation_holds₂ : RelationStatement p := SenBoundCusps.vertexRelation_holds₃ p
theorem cuspLogarithm_holds : CuspProperty p := SenBoundCusps.cuspLogarithm_holds₃ p
theorem derivationWithEigenvectors_holds : DerivationWithEigenvectors p := St.st_str p
theorem existsPrimitiveLevel_holds : PrimitivityStatement p := Pr.existsPrimitiveLevel_holds₂ p
theorem covectorEigenform₂ : CovectorEigenform p := SymmetryWeightVectors.covectorEigenform_holds p
theorem kummerSymbolOnInertiaFixedField_holds : InertiaSubgroupProperty p := SymmetryWeightVectors.symmetry_statement_holds p
theorem descentToClosedGroup_holds : FinalStep p := LongDifferences.descentToClosedGroup_holds₃ p

theorem depthFourStatement_of_senOperatorBoundFirst (hS : SenOperatorBoundFirst p) : DepthFourStatement p :=
  St.st_d4_of p (polynomialFunctionsSpan_holds p) (covectorEigenform₂ p) (derivationOnGradedPieces_holds p) (fallingFactorialRaisesLength₂ p) (lengthFourPart_holds p) (innerNilpotentAlgebraStep_holds₂ p) (vertexRelation_holds₂ p)
    (cuspLogarithm_holds p) (existsPrimitiveLevel_holds p) (kummerSymbolOnInertiaFixedField_holds p) (descentToClosedGroup_holds p) hS

end AbsoluteGrothendieck.SenOperatorTraceBound
