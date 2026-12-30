import Gln.AbcConjecture.NumberFields.LiouvilleRule.Model
import Gln.AbcConjecture.NumberFields.LiouvilleRule.WordsAndMirrors
import Gln.AbcConjecture.NumberFields.LiouvilleRule.LengthDimensionComparison
import Gln.AbcConjecture.NumberFields.LiouvilleRule.LimitOfTowers
import Gln.AbcConjecture.NumberFields.LiouvilleRule.LengthApproximation
import Gln.AbcConjecture.NumberFields.LiouvilleRule.LimitRule
import Gln.AbcConjecture.NumberFields.LiouvilleRule.AlongSequences

namespace AbcNumberFields

theorem machine : Machine :=
  G.machine_of_parts_model (G.dictionary_holds_of_bridge G.bridgeG) (G.towerLimitOfExactSystems_holds _)
    (G.lengthsOfLengthDimensionComparison_holds _) (G.liouvilleRule_holds _) (B.holdsAlongSequencesOf_holds _)

end AbcNumberFields
