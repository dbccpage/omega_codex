import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces.TracePrincipalParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces.PolesOfTraces

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem trA : TraceLogDerivPrincipalParts k F := traceLogDerivPrincipalParts_holds₂

theorem trB : PoleDetectedByTrace k F := poleDetectedByTrace_holds₂

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
