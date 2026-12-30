import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLabelLipschitz
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveFromWitness
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.WitnessSum
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.WitnessConstant
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OrderWitness
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OneOrderStandardFrame
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OneOrderTransport
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveFromOrders
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.OrbitCongruence

namespace AbcNumberFields.DegreeFree

theorem curveLawOf : CurveLawOf :=
  Continued.Curve.curveLawOfOrders_holds Continued.Curve.curveLabelLip Continued.Curve.curveFromWitness
    Continued.Curve.witnessBoxAt Continued.Curve.witnessConst Continued.Curve.orderWitness Continued.Curve.oneOrderStd
    Continued.Curve.oneOrderTransport Continued.orbitCongrAll

end AbcNumberFields.DegreeFree
