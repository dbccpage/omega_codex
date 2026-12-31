import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : PrincipalSeriesWeakEquation → WhittakerFunctionWeakEquation → PrincipalSeriesWeakEquation₂ := by
  intro h1 h2 𝕜 _ _ _ μ hμ n L hL f hf
  exact ⟨h1 𝕜 μ hμ n L hL f hf, fun c hc => h2 𝕜 μ hμ n L hL f hf c hc⟩

end GeneralLinearForms.Proofs₂.InducedFunctionalEquation
