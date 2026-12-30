import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SmoothTraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.CuspidalExpansion
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.Positivity
namespace UnitaryWhittaker.R
theorem side_holds : SmoothSpectralSide := side
theorem pos_holds (ad : SmoothTestFunctionsAdmissible) : PositivitySmallSupport := pos ad
theorem trace_cuspidal_expansion_holds : TraceCuspidalExpansion := trace_cuspidal_expansion
end UnitaryWhittaker.R
