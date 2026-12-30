import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportAndLaws
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.MatrixProducts
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.CongruentMatrices
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Transvections
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TeichmullerScaling
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Transport

namespace AbcNumberFields.DegreeFree

theorem transportOf : TransportOf :=
  Continued.Frames.transportOf_of Continued.Frames.movesMulOf Continued.Frames.movesCongrOf
    Continued.Frames.movesTransvectionOf Continued.Frames.movesScalingOf Continued.Frames.transportOfMoves

end AbcNumberFields.DegreeFree
