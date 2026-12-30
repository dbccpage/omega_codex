import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RieszSmoothing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def HaarMeasureProjectsToInfinity : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (M : (Ad k)ˣ), ∃ lam : Measure (GL (Fin n) (RankinSelbergDefinitions.EE k)), lam.IsHaarMeasure ∧
  ((Measure.haar : Measure (G k n)).restrict {y | Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y)}).map glInfiniteComponent = lam
def KernelProductAsIntegralAtInfinity : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (lam : Measure (GL (Fin n) (RankinSelbergDefinitions.EE k))), μ.IsAddHaarMeasure → lam.IsHaarMeasure →
  ∃ c : ℂ, ∀ (F : ι → GL (Fin n) 𝕜 → ℂ) (h : G k n → ℂ), (∀ i, Cpt (ex0 (F i))) → Continuous h → ∀ g, complexKernelOperatorProd μ A F h g = c * ∫ x, (∏ i, F i (A.gI i x)) * h (g * jE x) ∂lam
def KernelProductFiniteDifferenceBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n N₀ : ℕ) (ρ : ℝ) (F : ι → GL (Fin n) 𝕜 → ℂ), (∀ i, IsCompactlySupportedContDiffKernel N₀ ρ (F i)) → ∃ C δ : ℝ, 0 < δ ∧
  ∀ x z : GL (Fin n) (RankinSelbergDefinitions.EE k), ‖x.val - 1‖ ≤ δ → ‖∑ j ∈ Finset.range (N₀ + 1), (-1 : ℂ) ^ j * (N₀.choose j : ℂ) * ∏ i, F i (A.gI i ((x ^ j)⁻¹ * z))‖ ≤ C * ‖x.val - 1‖ ^ N₀
def BoundedLevelElementsCompact : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ) (ρ : ℝ),
  IsCompact {y : G k n | Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y) ∧ ∀ i, HasEntriesBoundedBy ρ (gA A i y)}

end GeneralLinearForms.ArchimedeanModels
