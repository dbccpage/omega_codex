import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Modulus
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.WittDigits
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.MeanBound
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LeafModulus
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.OneRowModulus
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.ModulusReduction

namespace AbcNumberFields.DegreeFree
open Continued Continued.Frames

theorem modulusLawOf : ModulusLawOf :=
  modulusLawOf_from wittDigits freshMeanBound leafModulusOf oneRowModulusFrom modulusReduceOf

end AbcNumberFields.DegreeFree
