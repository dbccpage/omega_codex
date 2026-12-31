import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.SaturationMeet
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.IndexSummable
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.WeightedIndexBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.LocalUpperBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.SumSubadditivity
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.MeetSubadditivity
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.LocalLowerBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.LogNormSum
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.GlobalBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.GlobalIndex

namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcNumberFields.DegreeFree.Laws

theorem lengthBound : LengthBound :=
  lengthBound_of boundFromParts lenModLe logNormSum

theorem lengthIndex : LengthIndex :=
  lengthIndex_of indexFromParts barInf supDefSummable supDefSumLe lenModSup lenModInf lenModLower logNormSum

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
