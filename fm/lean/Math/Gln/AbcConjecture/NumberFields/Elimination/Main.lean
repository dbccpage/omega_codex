import Gln.AbcConjecture.NumberFields.Elimination.PolynomialDependent
import Gln.AbcConjecture.NumberFields.Elimination.Normalisation
import Gln.AbcConjecture.NumberFields.Elimination.UniqueRemainder
import Gln.AbcConjecture.NumberFields.Elimination.RemainderWeight
import Gln.AbcConjecture.NumberFields.Elimination.MonicRelation
import Gln.AbcConjecture.NumberFields.Elimination.Determinant
import Gln.AbcConjecture.NumberFields.Elimination.Reduction
import Gln.AbcConjecture.NumberFields.Elimination.FrobeniusDescent
import Gln.AbcConjecture.NumberFields.Elimination.DivisorSupported
import Gln.AbcConjecture.NumberFields.Elimination.TwoPolynomials
import Gln.AbcConjecture.NumberFields.Elimination.DerivativeSupported
import Gln.AbcConjecture.NumberFields.Elimination.WittShift
import Gln.AbcConjecture.NumberFields.Elimination.PowerInBase
import Gln.AbcConjecture.NumberFields.Elimination.IndexOfPower
import Gln.AbcConjecture.NumberFields.Elimination.ExtremeWeights
import Gln.AbcConjecture.NumberFields.Elimination.IndexOfFactor
import Gln.AbcConjecture.NumberFields.Elimination.InvariantDerivations
import Gln.AbcConjecture.NumberFields.Elimination.DropCoordinate
import Gln.AbcConjecture.NumberFields.Elimination.ZeroEstimate
import Gln.AbcConjecture.NumberFields.Elimination.LowestForm
import Gln.AbcConjecture.NumberFields.Elimination.LowestZeros
import Gln.AbcConjecture.NumberFields.Elimination.TowerCoefficient
import Gln.AbcConjecture.NumberFields.Elimination.GridLemmaOneTower
import Gln.AbcConjecture.NumberFields.Elimination.GridLemma
import Gln.AbcConjecture.NumberFields.Elimination.Span
import Gln.AbcConjecture.NumberFields.Elimination.AlgebraicallyClosed
import Gln.AbcConjecture.NumberFields.Elimination.PositiveCharacteristic
import Gln.AbcConjecture.NumberFields.Elimination.CertificateOfClass
import Gln.AbcConjecture.NumberFields.Elimination.CertificateBound

noncomputable section
namespace AbcNumberFields.Elimination

theorem results : SpanWith gridBound ∧ Elim ∧ CertificateOfClassNonzero ∧ CertificateWith E.Cert.s0 E.Cert.mOf certificateDegree ∧
    ∀ d, GridAt d :=
  results_of
    polynomialDependent normalisation uniqueRemainder remainderWeight divisorSupported twoPolynomials monicRelationOf determinantOf reductionOf frobeniusDescentOf
    derivSupported wittShift powerInBaseOf indexOfPower extremeWeights indexOfFactorOf notKilled dropCoordinateOf zeroEstimateOf lowestForm
    lowestZeros towerCoefficient gridOneOf gridAllOf spanOf elimClosedOf elimOf certOfClassOf certWithOf

theorem spanWith_gridBound : SpanWith gridBound := results.1

theorem elim : Elim := results.2.1

theorem certOfClass : CertificateOfClassNonzero := results.2.2.1

theorem certWith_certificateDegree : CertificateWith E.Cert.s0 E.Cert.mOf certificateDegree := results.2.2.2.1

theorem gridAt (d : ℕ) : GridAt d := results.2.2.2.2 d

end AbcNumberFields.Elimination
