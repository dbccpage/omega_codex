import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Theorem

namespace GeneralLinearForms.NoTransfers
theorem end_potential : Descent.Potential := (rational TwistedTrace.twisted).2.2.2.2
theorem end_moves : St_moves := (gauss TwistedTrace.twisted s_growth).1
theorem end_core : Descent.Core := (gauss TwistedTrace.twisted s_growth).2.2
end GeneralLinearForms.NoTransfers
