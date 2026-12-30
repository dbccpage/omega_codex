import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.GammaZeroCount

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def LandauLemmaForIntegrals : Prop := ∀ (X : Type) [MeasurableSpace X] (l₀ : Measure X) (F l : X → ℝ) (g : ℂ → ℂ) (σ σ₀ : ℝ), Measurable F → Measurable l → (∀ p, 0 ≤ F p) → (∀ x : ℝ, σ < x → AnalyticAt ℂ g x) →
  (∀ x : ℝ, σ₀ < x → Integrable (fun p => F p * Real.exp (x * l p)) l₀ ∧ ((∫ p, F p * Real.exp (x * l p) ∂l₀ : ℝ) : ℂ) = g x) → ∀ x : ℝ, σ < x → Integrable (fun p => F p * Real.exp (x * l p)) l₀
def DyadicLastRowWeightComparison : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)), NuK ν → ∀ (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ),
  0 < n → 0 < x → Continuous W → (∀ (z : 𝕜ˣ) g, ‖W (blockScalarDiagonal n z * g)‖ = ‖W g‖) → (∀ y, 1 ≤ ‖y‖ → ‖y‖ ≤ 2 → 1 ≤ Φ y) → (∀ y, 0 ≤ Φ y) →
  INi μ ν (fun g => ((‖W g‖ ^ 2 * Φ (ArchimedeanWhittaker.lastRow₃ g) : ℝ) : ℂ) * mp g.val.det x) → ∃ A : ℕ, INi μ ν fun g => ((‖W g‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ g‖) ^ A : ℝ) : ℂ) * mp g.val.det x

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
structure FV (A : UniformInfinitePlaces k 𝕜 ι) (c : ℤ) (v : AdelicBoundedContinuous k n) (κ : G k n → ℂ) (W : ι → GL (Fin n) 𝕜 → ℂ) : Prop where
  pos : 0 < n
  cusp : IsCuspForm (v : G k n → ℂ)
  eig : ∀ᶠ u in cofinite, ∃ a, Sat u v a
  lev : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M v
  sm : IsSmoothVector₃ v
  fct : WhittakerFactorsAtInfinity A c v κ W
  wt : ∀ i, IsWhittakerTypeWithGauges (c : 𝕜) (W i)
end

def ConjugateVectorFactored : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (c : ℤ) (v : AdelicBoundedContinuous k n) κ W, FV A c v κ W →
  ∃ v' : AdelicBoundedContinuous k n, (∀ g, v' g = conj (v g)) ∧ FV A (-c) v' (fun y => conj (κ y)) (fun i g => conj (W i g)) ∧ ∀ u a, Sat u v a → Sat u v' (a.map conj)
def DualFactoredVectorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (c : ℤ) (v : AdelicBoundedContinuous k n) κ W, FV A c v κ W →
  ∃ (v' : AdelicBoundedContinuous k n) (κ' : G k n → ℂ), FV A (-c) v' κ' fun i g => W i (wl n * transposeInverse₃ g)
def FactorsSquareIntegrability : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∀ (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (c : ℤ) (v : AdelicBoundedContinuous k n) κ W, NuK ν → (c = 1 ∨ c = -1) → FV A c v κ W → (∀ i, ∃ g, W i g ≠ 0) → ∀ i, IsWeightedSquareIntegrable μ ν (W i)

end GeneralLinearForms.ArchimedeanParameters
