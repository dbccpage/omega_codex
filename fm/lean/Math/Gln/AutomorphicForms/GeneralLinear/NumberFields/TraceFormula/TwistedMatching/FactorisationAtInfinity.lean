import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.UnitGroupFactorisation

open NumberField MeasureTheory
open scoped Classical Matrix.Norms.Operator

namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

theorem dixmierMalliavinFactorisation_holds (k : Type) [Field k] [NumberField k] : DixmierMalliavinFactorisation k := fun m i b ν h =>
  have := FiniteDimensional.complete ℝ (Matrix (Fin m) (Fin m) (EE k))
  @BumpAutocorrelation.dm (Matrix (Fin m) (Fin m) (EE k)) _ _ _ this i b ν h

end GeneralLinearForms.TwistedTrace
