import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def LocalIntegralConvergenceFarRight : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (m n : ℕ) (h : m ≤ n) (ν : Measure (GL (Fin m) 𝕜)), NuK ν →
  ∀ (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin m) 𝕜 → ℂ) (Φ : (Fin m → 𝕜) → ℂ), IsWhittakerTypeWithGauges 1 W → IsWhittakerTypeWithGauges (-1) W' → Continuous Φ → ((m < n ∧ ∃ C, ∀ y, ‖Φ y‖ ≤ C) ∨ HasCompactSupport Φ) →
  ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → INi μ ν fun x => archZetaIntegrand h W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)
def St_mInf : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), μ.IsAddHaarMeasure →
  ∀ (m : ℕ) (ν : Measure (GL (Fin m) 𝕜)) (M : (Ad k)ˣ), NuK ν → IsModulus₂ Set.univ M → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Ψ : ι → GL (Fin m) 𝕜 → ℂ) (F : G k m → ℂ), Measurable F → IsInvariantUnipotentTrivialColumns 0 F →
  (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * σ) → (∀ (x : GL (Fin m) (EE k)) (σ : G k m), Near Set.univ 0 M σ → F (jE x * σ) = ∏ i, Ψ i (A.gI i x)) → (∀ i, Measurable (Ψ i) ∧ INi μ ν (Ψ i)) →
  Integrable F (qm k m 0) ∧ ∫ g, F g ∂qm k m 0 = c₀ * ∏ i, UnipotentQuotientIntegral₄ μ ν (Ψ i)
def RankinSelbergEqualRanks : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∀ (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (S : Finset (Pl k)) (a b : Sys k) (η η' : (Ad k)ˣ →* ℂ) (M : (Ad k)ˣ) (v v' : AdelicBoundedContinuous k n) κ κ' W W' (Φ : ι → (Fin n → 𝕜) → ℂ), 0 < n → NuK ν → IsUnramifiedCharacterOff (1 : k) S → IsChar η → IsChar η' → IsModulus₂ S M →
  In η S a v → In η' S b v' → Lev Set.univ M v → Lev Set.univ M v' → IsSmoothVector₃ v → IsSmoothVector₃ v' → WhittakerFactorsAtInfinity A 1 v κ W → WhittakerFactorsAtInfinity A (-1) v' κ' W' → κ 1 ≠ 0 → κ' 1 ≠ 0 → (∀ u ∉ S, (a u).prod ≠ 0 ∧ (b u).prod ≠ 0) → (∀ i, IsWhittakerTypeWithGauges 1 (W i) ∧ IsWhittakerTypeWithGauges (-1) (W' i)) →
  (∀ i, ContDiff ℝ ∞ (Φ i) ∧ HasCompactSupport (Φ i) ∧ Φ i 0 = 0) → ∃ (H : ℂ → ℂ) (u σ : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} ∧ ∀ s : ℂ, σ < s.re → ∏ i, zetaWithLastRowTest μ ν le_rfl (W i) (W' i) (Φ i) s ≠ 0 →
    HasProd (fun w : {w // w ∉ S} => (eulerFactorPolynomial (ten (a w) (b w)) (qs w.1 s))⁻¹) (H s / ((s - 1 - u * I) * ∏ i, zetaWithLastRowTest μ ν le_rfl (W i) (W' i) (Φ i) s))
def RankinSelbergUnequalRanks : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∀ (m n : ℕ) (h : m < n) (ν : Measure (GL (Fin m) 𝕜)) (S : Finset (Pl k)) (a b : Sys k) (η η' : (Ad k)ˣ →* ℂ) (M : (Ad k)ˣ) (v : AdelicBoundedContinuous k n) (v' : AdelicBoundedContinuous k m) κ κ' W W', 0 < m → NuK ν → IsUnramifiedCharacterOff (1 : k) S → IsChar η → IsChar η' → IsModulus₂ S M →
  In η S a v → In η' S b v' → Lev Set.univ M v → Lev Set.univ M v' → IsSmoothVector₃ v → IsSmoothVector₃ v' → WhittakerFactorsAtInfinity A 1 v κ W → WhittakerFactorsAtInfinity A (-1) v' κ' W' → κ 1 ≠ 0 → κ' 1 ≠ 0 → (∀ u ∉ S, (a u).prod ≠ 0 ∧ (b u).prod ≠ 0) → (∀ i, IsWhittakerTypeWithGauges 1 (W i) ∧ IsWhittakerTypeWithGauges (-1) (W' i)) →
  ∃ (H : ℂ → ℂ) (σ : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} ∧ ∀ s : ℂ, σ < s.re → ∏ i, ze μ ν h.le (W i) (W' i) s ≠ 0 →
    HasProd (fun w : {w // w ∉ S} => (eulerFactorPolynomial (ten (a w) (b w)) (qs w.1 s))⁻¹) (H s / ((s - 1) * ∏ i, ze μ ν h.le (W i) (W' i) s))

end GeneralLinearForms.ArchimedeanParameters
