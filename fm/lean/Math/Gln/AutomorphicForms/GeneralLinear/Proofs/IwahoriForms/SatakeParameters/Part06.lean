import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.UnramifiedPrincipalSeriesMap
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriSatakeSixth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem main : IwahoriExponentsProperty → ExponentMultisetUnique → St_uni := by
  intro hexq huni k _ _ _ v f g α β hα hβ hS
  exact huni k v f α β hα (hexq k v f g β hS hβ)

end GeneralLinearForms.Proofs₂.IwahoriSatakeSixth
