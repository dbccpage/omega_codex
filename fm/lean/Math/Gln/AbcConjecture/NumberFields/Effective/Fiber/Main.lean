import Gln.AbcConjecture.NumberFields.Effective.Fiber.Assembly
import Gln.AbcConjecture.NumberFields.Effective.Representatives.Main
import Gln.AbcConjecture.NumberFields.Effective.Fiber.CurveBound
import Gln.AbcConjecture.NumberFields.Effective.Fiber.Reduction
import Gln.AbcConjecture.NumberFields.Effective.Fiber.DatumExistence
import Gln.AbcConjecture.NumberFields.Effective.Fiber.Finiteness
import Gln.AbcConjecture.NumberFields.Effective.Fiber.CenteredNorm
import Gln.AbcConjecture.NumberFields.Effective.Fiber.GoodPrimeBound
import Gln.AbcConjecture.NumberFields.Effective.Fiber.Steps
import Gln.AbcConjecture.NumberFields.Effective.Fiber.NumericalBounds

namespace AbcNumberFields.E.Fiber
open AbcNumberFields.E.Rep

theorem fiberLemmas : FiberLemmas :=
  fiberLemmas_of varTop setupLemmas_holds representativeLaws_holds
    FiberCurveBound.Datum.existsDatum_of
    FiberCurveBound.Datum.offNodesOfAdmissibleOf_holds
    FiberCurveBound.FibFin.massSub_of
    FiberCurveBound.FibFin.fibFin_of
    FiberCurveBound.NrmFib.nrmFibEq_of
    FiberCurveBound.StepFib.stepFib_of
    FiberCurveBound.CurveAt.curveAt_of
    FiberCurveBound.RedFib.redFib_of
    FiberCurveBound.FibRep.fibRep_of

theorem fibNum : FibNum :=
  fibNum_of_fiberLemmas varTop setupLemmas_holds representativeLaws_holds fiberLemmas FiberCurveBound.NumFromLemmas.numFib_of_fiberLemmas

end AbcNumberFields.E.Fiber
