import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.FromDigitPatterns
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.Main
import Gln.AnabelianGeometry.Foundations.Assembly.WordOperators.FixedFromSourceMatrices

namespace PadicSections
namespace G
namespace WittIntegralReciprocalRoots

open KummerReductionSourceData DigitBackgroundSet

theorem coreM_of_fixedWordsExistence (hF : FixedWordsExistence) : CoreM :=
  coreM_of_parts (fun {K} _ => d6b_holds (K := K)) rootsLeaf_holds hF

theorem coreM_of_srcB (h0 : IdempotentCornerMaps.S0) (hR : Hzk.R1c) (hB : WordOperatorStatements.SourceMatrixBound) : CoreM :=
  coreM_of_fixedWordsExistence (WordOperatorStatements.fixedWordsExistence_of_srcB h0 hR hB)

end WittIntegralReciprocalRoots
end G
end PadicSections
