import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Renaming
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.WittDigits
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.HyperplaneModule
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.LineOffFixedIndex
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.SwapExists
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.VectorImage
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.FixedIndex
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.ZetaSupport
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.ModelLineMove
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.SupportedWordsOfDigits
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.FarWordMove
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.FarOrbit
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.DisjointGradings
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingLaws
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.ModelCancellation

namespace AbcNumberFields.DegreeFree
open Continued Continued.Line

theorem lineRenaming : LineRenaming :=
  lineRenaming_of lineAtFar swapExists moveVecFacts farName zetaOnName modelLineMove (wordsOnOfDigits wittDigits)
    farWordMove farOrbit hypZeta modelOffKeeps renamingLaws modelCancelFar

end AbcNumberFields.DegreeFree
