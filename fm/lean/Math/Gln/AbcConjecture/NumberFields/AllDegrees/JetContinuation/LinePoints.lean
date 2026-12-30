import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.LinePoints
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.WittDigits
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.ZeroShift
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.LineCancellation
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Limits
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.WordsOfDigits
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.CongruentVectors
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.IntegerVectors
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.LineMove
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.LineTorus
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.SwapFixesLine
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.SwapCommute
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.SwapTorus
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.UnimodularInduction

namespace AbcNumberFields.DegreeFree
open Continued Continued.Line

theorem linePointsOf : LinePointsOf :=
  linePointsOf_of wittDigits nearZeroEq lineCancel overLimit wordsOfDigits ptCongr lineBase lineMove lineTorus
    swapBase swapCommute swapTorus unimodularReach

end AbcNumberFields.DegreeFree
