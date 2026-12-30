import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.FromTwoParts
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.SumFromParts
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.Membership

namespace PadicSections
namespace G

theorem levelZeroClauseViaMackey_of_parts (hC1 : LevelZeroCyclicClassLocallyConstant) (hL : LevelOfIndexPrimeTo) (hK : KummerInducedCharacterAtLevel) : LevelZeroClauseViaMackey :=
  levelZeroClauseViaMackey_of (partnersMemSmallIndex_of hC1) (inducedCharacterAtPartners_of hL hK)

end G
end PadicSections
