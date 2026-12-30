import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.ComplexMultiplication
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.Main
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
namespace TotallyRealModularity
theorem hasseWeil_totallyReal_textbook : EllipticCompletedLFunction.Main := hasseWeil_textbook_of_main mainZ
theorem topE : Main ∧ HasseWeilTotallyReal ∧ SatoTateNonCMTotallyReal ∧ SerreCMCriterion ∧ RealJModularityCMField ∧ ReciprocalGenusTwoModularity ∧ TotallyRealEllipticStatement.Main ∧ EllipticCompletedLFunction.Main :=
  ⟨main, mainZ, satoTateCM, cmCrit, realJAll, genus2, totallyRealEllipticStatement_holds, hasseWeil_totallyReal_textbook⟩
end TotallyRealModularity
