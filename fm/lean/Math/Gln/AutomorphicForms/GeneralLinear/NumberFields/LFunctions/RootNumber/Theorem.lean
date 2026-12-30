import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.LocalEquationUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.IwahoriConstants
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.PositiveConstants
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.FunctionalEquationConstants
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.ArchimedeanConstant
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.ProductFormulaRational
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Lift
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.GodementJacquetTwist
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.TwistedEquations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Inductivity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.DedekindZeta
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.ProductFormula
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.DeepTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.ArtinExponent

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem three : Three := three_of s_cancel eqnApi s_zeta s_eps iwahoriConstants_holds s_side explicitFunctionalEquationStep_holds s_arch rationalRootNumberProductStep_holds s_lift explicitGodementJacquetStep_holds s_twist s_ind dedekindZetaRootNumberOne_holds numberFieldRootNumberProductStep_holds

theorem joinEps : JoinEps := joinEps_of three

theorem equal (t : AllWeakTransfers) (h : Match) : ∀ R : Family, IsRec R → ∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K], Local K ∧ Iwahori K ∧ Product K ∧ Equal K R :=
  equal_of one (numberFieldConductorFormulaStep_holds eqnApi s_codim (s_mass s_codim) s_zeta herbrandIntegralFormula_holds) three s_codim s_lift s_deep s_equal t h

theorem joinEqual_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinEqual :=
  fun hI _ _ hK hC hB t => equal t (match_of H hI hK hC hB t)

end GeneralLinearForms.EpsilonFactors₂
