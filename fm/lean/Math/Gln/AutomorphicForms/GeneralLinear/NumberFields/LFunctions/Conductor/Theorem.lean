import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.LocalFactorsAgree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.FunctionalEquationUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanIntegrand
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.WeilMeasureMass
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.MeasureAndSpectrum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.AtomAtZero
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.DedekindZeta
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.ZerosGiveConductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.RationalField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.HerbrandFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.NumberField

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem eqnApi : FunctionalEquationRules := s_eqn s_cancel

theorem one : One := one_of s_cross (rationalConductorFormulaStep_holds eqnApi s_codim (s_mass s_codim) s_atom s_zeta s_xi)

theorem conductor (t : AllWeakTransfers) (h : Match) : ∀ R : Family, IsRec R → ∀ (K : Type) [Field K] [NumberField K], Conductor K R :=
  conductor_of one (numberFieldConductorFormulaStep_holds eqnApi s_codim (s_mass s_codim) s_zeta herbrandIntegralFormula_holds) t h

theorem joinCond_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinCond :=
  fun hI _ _ hK hC hB t => conductor t (match_of H hI hK hC hB t)

end GeneralLinearForms.EpsilonFactors₂
