import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelAdjoints

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def ZetaDerivativeAsKernelOperator : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (L : List CharacterEntry) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (s₀ : ℂ) (m : ℕ), IsSelfDualMeasure μ → ∃ F : GL (Fin n) 𝕜 → ℂ, IsRapidlyIntegrableKernel μ F ∧
  ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ), GG μ j L w → ∀ (g : H) (E : ℂ → ℂ) (σ : ℝ), Differentiable ℂ E →
    (∀ s : ℂ, σ < s.re → ((L : Multiset CharacterEntry).map fun x => iL 𝕜 (x.1, s + x.2)).prod * GodementJacquetIntegralLeft μ j w Ψ (0, s) g = E s) → iteratedDeriv m E s₀ = Rb μ j F w g
def ModelWhittakerGodementJacquet : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (c : ℤ) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (L L' : ι → List CharacterEntry),
  IsSelfDualMeasure μ → (c = 1 ∨ c = -1) → IsClosedInvariantFormSpace f M 𝒰 → IsArchimedeanParameterList μ A f L → HasPrincipalSeriesWhittakerModel μ A c L' 𝒰 → (∀ i, (L' i).length = f.n) → ∀ i, ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (L' i), GG μ (MonoidHom.id _) (L i) (Wf μ (c : 𝕜) (L' i) φ)

end GeneralLinearForms.ArchimedeanModels
