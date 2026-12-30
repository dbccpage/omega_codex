import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.BoundFromOneStream
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.OneStreamBound

namespace PadicSections
namespace G
namespace WordOperatorStatements

theorem patternValuationBound_of_model (hR : Hzk.R1c) : PatternValuationBound := patternValuationBound_of_singleStream (singleStreamValuationBound_of_model hR)

end WordOperatorStatements
end G
end PadicSections
