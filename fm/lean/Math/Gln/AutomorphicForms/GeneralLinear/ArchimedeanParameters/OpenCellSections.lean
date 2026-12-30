import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SquareIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def St_cell : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (F : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) → ℂ), ContDiff ℝ ∞ F → HasCompactSupport F →
  ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ u, f (wl n * nN u) = F u
def WhittakerAtOneNonvanishing : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (c : 𝕜) (L : List CharacterEntry), c ≠ 0 → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, Wf μ c L f 1 ≠ 0

end GeneralLinearForms.ArchimedeanParameters
