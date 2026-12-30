import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.DerivativesOfTranslates

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def IntegrableKernelPreservesClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (i : ι) (F : GL (Fin f.n) 𝕜 → ℂ), μ.IsAddHaarMeasure → Continuous F → IGc μ F → ∀ w, InCuspidalClass f w → (cJ μ A i F w = 0 ∨ InCuspidalClass f (cJ μ A i F w)) ∧ ∀ M, Lev Set.univ M w → Lev Set.univ M (cJ μ A i F w)
def ZetaIntegralSpanFiniteDimensional : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k), Pure f → ∀ (τ : k →+* ℂ), ∀ Ψ ∈ PolynomialGaussianFunctions f.n, ∃ σ : ℝ,
  FiniteDimensional ℂ (Submodule.span ℂ {v : G k f.n → ℂ | ∃ s : ℂ, σ < s.re ∧ v = LocalGodementJacquetZeta volume (jA A τ) Ψ f.φ s})

end GeneralLinearForms.ArchimedeanModels
