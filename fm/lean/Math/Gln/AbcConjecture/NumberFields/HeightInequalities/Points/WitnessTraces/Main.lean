import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.CharpolyHeight
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.CommonDenominator
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.TraceFinitePlace
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.TraceInfinitePlace
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.TraceDual
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.MonomialSpan
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.SlopesUnderFunctional
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.ScaledEquation
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.TraceBoundAtPoint
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.SpanningTraceFields
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.Assembly

namespace AbcNumberFields.Points
open AbcNumberFields.Extra.Points.TraceWitnessOf

theorem traceWitnessOf : TraceWitnessOf := fun H =>
  traceWitnessOfParts_holds (denominatorOf H charpolyHeight) charpolyHeight monomialSpan (traceSelectOf traceDual)
    (pointBoundOf slopeMaps scaledEquation traceFinite traceInfinite)

end AbcNumberFields.Points
