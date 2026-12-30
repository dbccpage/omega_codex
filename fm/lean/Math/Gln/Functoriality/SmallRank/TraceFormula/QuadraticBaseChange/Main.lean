import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.Main
import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.PlaceCorrespondence
import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.GeometricComparison
import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.ArchimedeanDescent
import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.Separation
namespace UnitaryWhittaker.M
theorem quadratic_baseChangeStep_holds : BaseChangeStep := step TotallyRealFunctoriality.atom lf desc R.adms R.side (R.pos R.adms) R.trace_cuspidal_expansion dict (tri (gc lf unit desc) dict R.adms)
  (quadraticSeparationExpansion_of_traceCuspidalExpansion dict R.trace_cuspidal_expansion)
theorem quadratic_baseChange_totallyComplex (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) : UPm :=
  quadraticBaseChangeOfStep_holds smo gl ex existsArchimedeanInclusion_holds lf (SimpleTraceFormula.fib px smo gl) R.eta (R.CMInductionStep.gx gl ex) quadratic_baseChangeStep_holds
end UnitaryWhittaker.M
