import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.FromSourceMatrices
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.TraceBound

namespace PadicSections
namespace G
namespace WittIntegralReciprocalRoots

open KummerReductionSourceData

theorem coreM_holds : CoreM := coreM_of_fixedWordsExistence fixedWordsExistence_holds

end WittIntegralReciprocalRoots
end G
end PadicSections
