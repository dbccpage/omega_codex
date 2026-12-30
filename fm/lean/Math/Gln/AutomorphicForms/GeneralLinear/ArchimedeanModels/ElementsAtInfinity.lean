import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpProducts

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

structure IsPrincipalSeriesIntertwiner₂ (A : UniformInfinitePlaces k 𝕜 ι) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (x : ι → List CharacterEntry) (P : (ι → GL (Fin n) 𝕜 → ℂ) → AdelicBoundedContinuous k n) : Prop where
  ne : ∃ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) ∧ P φ ≠ 0
  bd : ∃ (N : ℕ) (C : ℝ), ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → ∀ B : ι → ℝ, (∀ i, PBk N (φ i) (B i)) → ‖P φ‖ ≤ C * ∏ i, B i
  mem : ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → P φ ∈ 𝒱
  eq : ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → ∀ (i : ι) (g : GL (Fin n) 𝕜), P (Function.update φ i fun y => φ i (y * g)) = RepresentationAtInfinitePlace A i g (P φ)
  lin : ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → ∀ (i : ι), ∀ φ' ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (mir (x i)), ∀ a : ℂ, P (Function.update φ i (a • φ i + φ')) = a • P φ + P (Function.update φ i φ')

def ElementAtInfinityEqProductOfParts : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (x : GL (Fin n) (RankinSelbergDefinitions.EE k)), (jE x : G k n) = pj A fun i => A.gI i x
def FiniteAndInfiniteElementsCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (y : G k n) (x : GL (Fin n) (RankinSelbergDefinitions.EE k)), glInfiniteComponent y = 1 → y * jE x = jE x * y
def PrincipalSeriesWhittakerFunctional : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (x : ι → List CharacterEntry) (P : (ι → GL (Fin f.n) 𝕜 → ℂ) → AdelicBoundedContinuous k f.n) (c : ℤ), IsSelfDualMeasure μ → (c = 1 ∨ c = -1) → (∀ i, (x i).length = f.n) → (∀ v ∈ 𝒱, v = 0 ∨ InCuspidalClass f v) → IsPrincipalSeriesIntertwiner₂ A 𝒱 x P →
  ∀ y : G k f.n, glInfiniteComponent y = 1 → ∃ κ : ℂ, ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → co (c : k) 0 (P φ) y = κ * ∏ i, lam μ (c : 𝕜) (mir (x i)) (φ i)

end GeneralLinearForms.ArchimedeanModels
