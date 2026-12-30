import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.LowRank
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.EulerFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.InducedConductors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.GrowthBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.EllipticCurves
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.ArtinRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Automorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Main

namespace GeneralLinearForms.RankTwo
variable (K : Type) [Field K] [NumberField K]

theorem low : St_low K := low_of (NoTransfers.automorphyOverRat_of_twisted TwistedTrace.twisted) fun _ _ _ _ _ _ hE hA _ _ _ _ an => ⟨s_factors hE hA, s_cond an, s_growth an⟩
theorem two : St_two K := two_of (NoTransfers.automorphyOverRat_of_twisted TwistedTrace.twisted) (low K) (s_curve K) (s_artin K)

end GeneralLinearForms.RankTwo
