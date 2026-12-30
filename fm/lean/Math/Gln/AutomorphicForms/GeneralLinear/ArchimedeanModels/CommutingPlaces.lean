import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def DistinctPlacesCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (i j : ι), i ≠ j → ∀ x y : GL (Fin n) 𝕜, (jA A i x : G k n) * jA A j y = jA A j y * jA A i x
def St_fkG : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (kL kR : 𝕜ˣ → ℂ) (w : H → ℂ), IsSelfDualMeasure μ → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → LG j w →
  (FEk μ j kL kR w ↔ ∀ a Ψ g, Rb μ j (FunctionalEquationKernelDifference μ kL kR a Ψ) w g = 0)
def InfinitesimalCharacterOfCoefficients : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (τ : AdelicBoundedContinuous k f.n →ₗ[ℂ] ℂ) (i : ι) (p p' : Multiset ℂ), IsClosedInvariantFormSpace f M 𝒰 → (∀ v, v ∈ 𝒱 ↔ v ∈ 𝒰 ∧ IsSmoothVector₃ v) → Ctv (DerivativeWordsBound A) 𝒱 τ → (∀ v ∈ 𝒱, InfAt (jA A i) v p ∧ ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter (jA A i) v p') →
  ∀ v ∈ 𝒱, InfAt (MonoidHom.id _) (TwistedWhittakerCoefficient (RepresentationAtInfinitePlace A i) τ 0 v) p ∧ ArchimedeanModels.HasConjugateInfinitesimalCharacter (MonoidHom.id _) (TwistedWhittakerCoefficient (RepresentationAtInfinitePlace A i) τ 0 v) p'
def FunctionalEquationOfCoefficients : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (τ : AdelicBoundedContinuous k f.n →ₗ[ℂ] ℂ) (i : ι) (kL kR : 𝕜ˣ → ℂ), IsSelfDualMeasure μ → IsClosedInvariantFormSpace f M 𝒰 → (∀ v, v ∈ 𝒱 ↔ v ∈ 𝒰 ∧ IsSmoothVector₃ v) → Ctv (DerivativeWordsBound A) 𝒱 τ → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → (∀ v ∈ 𝒱, FEk μ (jA A i) kL kR v) →
  ∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) kL kR (TwistedWhittakerCoefficient (RepresentationAtInfinitePlace A i) τ 0 v)

end GeneralLinearForms.ArchimedeanModels
