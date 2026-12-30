import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.PlaceCorrespondence
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.GeometricComparison
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.ArchimedeanDescent
import Gln.Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.ArchimedeanGroup
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralSide
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.Separation
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.InductionStep
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.TanneryLimit
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.PeakElements
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
namespace UnitaryWhittaker.R
theorem cm_baseChangeStep_holds : BaseChangeStep := CMInductionStep.step TotallyRealFunctoriality.atom lf desc adms side (pos adms) trace_cuspidal_expansion dict (tri (gc lf unit desc) dict adms) (cmSeparationExpansion_of_cmPlaceDictionary dict trace_cuspidal_expansion)
theorem cm_baseChange_totallyReal (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) : TotallyRealFunctoriality.UPr :=
  cmBaseChangeOfStep_holds smo gl ex existsInfinitePlaceMatching_holds lf (SimpleTraceFormula.fib px smo gl) eta (CMInductionStep.gx gl ex) cm_baseChangeStep_holds
end UnitaryWhittaker.R
