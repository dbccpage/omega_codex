import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Frame.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Frame.FrameRows
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Frame.WordLeftLimit
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Frame.WordsUnderLatticeMaps
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Frame.FrameToUniform
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Frame.UniformIndependence

namespace AbcNumberFields.DegreeFree.Words

theorem frameLengths : FrameLengths :=
  frameLengths_of (frameToUniform frameRows (wordNearEq wordLeftLimit)) (uniformFree frameRows)

end AbcNumberFields.DegreeFree.Words
