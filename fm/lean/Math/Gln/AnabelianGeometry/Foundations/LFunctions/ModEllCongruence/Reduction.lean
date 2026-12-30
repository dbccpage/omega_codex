import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Assembly
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.KummerCoverData
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.ReversePolynomials
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.ReductionMap

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

theorem lPolynomialComparisonModPrime_of_hypotheses (hd : B.PlaceDegreeAutInvariant.{0}) (hk : KummerDescription) (ho : LPolynomialDeterminantFormulaModPrime) (hr : FrobeniusPowerResidueInclusion)
    (hsl : CharpolyRestrictionDivisibility) (hp : SourceGaloisDataForLargePrimes) (ht : TransferStatement₂) (hg : CharacterLPolynomial.RamifiedSUnitLPolynomialBound) (he : CharacterLPolynomial.FunctionFieldHasGenus)
    (hl : CharacterLPolynomial.ProjectiveLineFourPlaces) (hu : SUnitExceptionalSet.SourceMonomialIsSUnit) : SUnitExceptionalSet.LPolynomialComparisonModPrime :=
  lPolynomialComparisonModPrime_of (int_of hg he hl hu) (side_of (sideGal_of hd hk ho hr) hsl) hp teichmullerRingMapToPrimeField_holds rev_holds ht hl hu

end LFunctionModPrime
end G
end PadicSections
