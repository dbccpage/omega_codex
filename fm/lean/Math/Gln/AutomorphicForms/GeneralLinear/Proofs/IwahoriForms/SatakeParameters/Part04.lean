import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriSatakeFourth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : SatakeUniqueness.SatakeParametersUnique₂ → TwistedOrderClassInvariance := by
  intro hsatU k _ _ _ v ϖ t f g ξ o hS hO
  obtain ⟨θ, f', hθ, hcu, hTw, hGs⟩ := hO
  refine ⟨θ, f', hθ, hcu, ?_, hGs⟩
  filter_upwards [hS, hTw] with u ⟨a, h1, h2⟩ ⟨a', e, h3, h4, h5⟩
  have : a = a' := hsatU k f u a a' h1 h3
  exact ⟨a, e, h2, h4, this ▸ h5⟩

end GeneralLinearForms.Proofs₂.IwahoriSatakeFourth
