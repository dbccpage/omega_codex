import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.HolomorphicFamilies

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

def WhittakerBlockIntegrable : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ), r < n → ∀ W : GL (Fin n) 𝕜 → ℂ, IsWhittakerTypeWithGauges 1 W →
  ∀ (x : GL (Fin r) 𝕜) (y : GL (Fin n) 𝕜), Integrable (fun Y => W (sg n ^ r * hY x Y * y)) (muM μ r (n - r - 1))

end GeneralLinearForms.ArchimedeanRankinSelberg
