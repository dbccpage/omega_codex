import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def FinitePartSetMeasureFormula : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), μ.IsAddHaarMeasure →
  ∀ (m : ℕ) (ν : Measure (GL (Fin m) 𝕜)) (M : (Ad k)ˣ) (Ω : Set (G k m)), NuK ν → IsModulus₂ Set.univ M →
  (∀ z ∈ Ω, glInfiniteComponent z = 1 ∧ ∀ v, NK v z) → (∀ y z : G k m, Uni y → glInfiniteComponent y = 1 → (y * z ∈ Ω ↔ z ∈ Ω)) → (∀ z σ : G k m, Near Set.univ 0 M σ → (z * σ ∈ Ω ↔ z ∈ Ω)) → (1 : G k m) ∈ Ω →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Ψ : ι → GL (Fin m) 𝕜 → ℂ) (F : G k m → ℂ), Measurable F → IsInvariantUnipotentTrivialColumns 0 F →
  (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (z : G k m), Uni y ∧ z ∈ Ω ∧ g = y * jE x * z) → (∀ (x : GL (Fin m) (EE k)), ∀ z ∈ Ω, F (jE x * z) = ∏ i, Ψ i (A.gI i x)) → (∀ i, Measurable (Ψ i) ∧ INi μ ν (Ψ i)) →
  Integrable F (qm k m 0) ∧ ∫ g, F g ∂qm k m 0 = c₀ * ∏ i, UnipotentQuotientIntegral₄ μ ν (Ψ i)
def FinitePartSetEulerContinuation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), μ.IsAddHaarMeasure →
  ∀ (m : ℕ) (ν : Measure (GL (Fin m) 𝕜)) (κ₀ : ℝ) (S : Finset (Pl k)) (M M₀ : (Ad k)ˣ) (Ω : Set (G k m)) (K : ℕ → ℝ) (a b : G k m → ℂ) (E : Pl k → ℂ → ℂ) (s₀ P C₀ : ℂ) (K' Kb : ℝ) (Ψ : ι → GL (Fin m) 𝕜 → ℂ),
  0 < m → 0 ≤ κ₀ → s₀.re ≤ κ₀ + m → NuK ν → IsModulus₂ Set.univ M →
  (∀ z ∈ Ω, glInfiniteComponent z = 1 ∧ ∀ v, NK v z) → (∀ y z : G k m, Uni y → glInfiniteComponent y = 1 → (y * z ∈ Ω ↔ z ∈ Ω)) → (∀ z σ : G k m, Near Set.univ 0 M σ → (z * σ ∈ Ω ↔ z ∈ Ω)) → (1 : G k m) ∈ Ω →
  (∀ N, Ga 0 N M₀ (K N) a) → (∀ g, ‖b g‖ ≤ Kb) → Measurable (fun g => a g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => a g * b g) → IsInvariantUnipotentTrivialColumns 0 (fun g => ‖a g‖) →
  (∀ g, a g * b g ≠ 0 → (∀ v ∉ S, NK v g) → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (z : G k m), Uni y ∧ z ∈ Ω ∧ g = y * jE x * z) →
  Loc S 1 κ₀ (fun g => a g * b g) E → Cont (fun g => a g * b g) κ₀ s₀ P K' → C₀ ≠ 0 → (∀ x, ∀ z ∈ Ω, a (jE x * z) * b (jE x * z) = C₀ * ∏ i, Ψ i (A.gI i x)) → (∀ i, Measurable (Ψ i)) →
  ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧ ∀ s : ℂ, κ₀ + m < s.re → (∀ i, INi μ ν fun x => Ψ i x * mp x.val.det (s - κ₀)) → ∏ i, UnipotentQuotientIntegral₄ μ ν (fun x => Ψ i x * mp x.val.det (s - κ₀)) ≠ 0 →
    HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (H s / ((s - s₀) * ∏ i, UnipotentQuotientIntegral₄ μ ν fun x => Ψ i x * mp x.val.det (s - κ₀)))

end GeneralLinearForms.ArchimedeanParameters
