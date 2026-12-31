import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CommutingPlaces
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

open scoped BoundedContinuousFunction

def WhittakerCoefficientCommutesWithKernel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (c : k) (i : ι) (F : GL (Fin n) 𝕜 → ℂ),
  μ.IsAddHaarMeasure → IsRapidlyIntegrableKernel μ F → ∀ (v : AdelicBoundedContinuous k n) g, co c 0 (cJ μ A i F v) g = GeneralLinearIntegral μ fun x => F x * co c 0 v (g * jA A i x)
def ClassWhittakerCoefficientNonzero : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (c : k), c ≠ 0 → ∀ w : AdelicBoundedContinuous k f.n, InCuspidalClass f w → ∃ g, co c 0 w g ≠ 0
def AnnihilatorKillsWhittakerFunctions : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (L : List CharacterEntry) (F : GL (Fin n) 𝕜 → ℂ), IsSelfDualMeasure μ → c ≠ 0 → IsRapidlyIntegrableKernel μ F → (∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ g, Rb μ (MonoidHom.id _) F φ g = 0) →
  ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ a b, GeneralLinearIntegral μ (fun x => F x * Wf μ c L φ (a * x * b)) = 0
def RieszRepresentationWithSmoothing : Prop := ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] (V V₀ : Submodule ℂ (X →ᵇ ℂ)) (T T' : V₀ →ₗ[ℂ] V₀) (Λ : V₀ →ₗ[ℂ] ℂ) (C C' : ℝ),
  IsClosed (V : Set (X →ᵇ ℂ)) → V₀ ≤ V → 0 ≤ C → (∀ b : V₀, ‖(T' b).1‖ ≤ C * ∫ x, ‖b.1 x‖ ∂ν) → (∀ a b : V₀, ∫ x, (T a).1 x * conj (b.1 x) ∂ν = ∫ x, a.1 x * conj ((T' b).1 x) ∂ν) → 0 ≤ C' →
  (∀ b : V₀, ‖Λ b‖ ^ 2 ≤ C' * ∫ x, ‖b.1 x‖ ^ 2 ∂ν) → ∃ p ∈ V, (∀ b : V₀, Λ (T b) = ∫ x, b.1 x * conj (p x) ∂ν) ∧ ‖p‖ ≤ C * √(ν.real Set.univ) * √C'

end GeneralLinearForms.ArchimedeanModels
