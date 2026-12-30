import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals

def cvK {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (W κ : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : ℂ := GeneralLinearIntegral μ fun x => W (g * x) * κ x

def NumberFieldWithOneInfinitePlace : Prop := ∀ (𝕜 : Type) [RCLike 𝕜], ∃ (k : Type) (_ : Field k) (_ : NumberField k), Nonempty (ArchimedeanParameters.UniformInfinitePlaces k 𝕜 Unit)
def ConvolvedWhittakerFunctionalEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, IsSelfDualMeasure μ → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → ∀ v ∈ 𝒱, ∃ r₀ : ℕ, ∀ κ : GL (Fin (1 + l)) 𝕜 → ℂ, Measurable κ →
  IGc μ (fun x => κ x * (ArchimedeanParameters.bn x ^ r₀ : ℝ)) → ∀ a : 𝕜ˣ, Integrable (L3 (cvK μ (TwistedWhittakerCoefficient R ℓ z v) κ) kL a 1 0) (μ.prod (Measure.pi fun _ => μ)) ∧
    Integrable (R3 (cvK μ (TwistedWhittakerCoefficient R ℓ z v) κ) kR a 1 0) (μ.prod (Measure.pi fun _ => μ)) ∧
    ∫ q, L3 (cvK μ (TwistedWhittakerCoefficient R ℓ z v) κ) kL a 1 0 q ∂μ.prod (Measure.pi fun _ => μ) = ∫ q, R3 (cvK μ (TwistedWhittakerCoefficient R ℓ z v) κ) kR a 1 0 q ∂μ.prod (Measure.pi fun _ => μ)
def ConvolvedWhittakerMellinTransform : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR σ₀ H, IsSelfDualMeasure μ → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → ∃ σ₁ : ℝ, ∀ ρ : ℝ, ∃ r₁ : ℕ, ∀ κ : GL (Fin (1 + l)) 𝕜 → ℂ, Measurable κ →
  IGc μ (fun x => κ x * (ArchimedeanParameters.bn x ^ r₁ : ℝ)) → ∀ e : GL (Fin (1 + l)) 𝕜 → 𝒱, (∀ x, (e x).val = R x (e 1).val) →
    DifferentiableOn ℂ (fun s => GeneralLinearIntegral μ fun x => H 0 (e x) s * (mp x.val.det z * κ x)) (Metric.ball 0 ρ) ∧
    (∀ s₀ ∈ Metric.ball (0 : ℂ) ρ, ∀ m, (∀ v, iteratedDeriv m (H 0 v) s₀ = 0) → iteratedDeriv m (fun s => GeneralLinearIntegral μ fun x => H 0 (e x) s * (mp x.val.det z * κ x)) s₀ = 0) ∧
    ∀ s : ℂ, σ₁ < s.re → s.re < ρ → IUc μ (fun t => cvK μ (TwistedWhittakerCoefficient R ℓ z (e 1).val) κ (a1 t) * ch (0, s) t) ∧
      (s ∈ Metric.ball (0 : ℂ) ρ → GeneralLinearIntegral μ (fun x => H 0 (e x) s * (mp x.val.det z * κ x)) = UnitsIntegral μ (fun t => cvK μ (TwistedWhittakerCoefficient R ℓ z (e 1).val) κ (a1 t) * ch (0, s) t) * ReciprocalGammaProduct 𝕜 l p p' (0, s))
def ConvolvedWhittakerKernelExists : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, IsSelfDualMeasure μ → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → ∃ v ∈ 𝒱, ∀ (r : ℕ) (s₁ : ℂ), ∃ (κ : GL (Fin (1 + l)) 𝕜 → ℂ) (Bh : ℂ → ℂ), Measurable κ ∧
  IGc μ (fun x => κ x * (ArchimedeanParameters.bn x ^ r : ℝ)) ∧ Differentiable ℂ Bh ∧ Bh s₁ ≠ 0 ∧
  (∀ σ : ℝ, Integrable (fun q : 𝕜 × (Fin (1 + l - 2 - 0) → 𝕜) => cvK μ (TwistedWhittakerCoefficient R ℓ z v) κ (sg (1 + l) * uj 0 q.1 q.2) * (md q.1 ^ σ : ℝ)) (μ.prod (Measure.pi fun _ => μ))) ∧
  ∀ s, ∫ q : 𝕜 × (Fin (1 + l - 2 - 0) → 𝕜), cvK μ (TwistedWhittakerCoefficient R ℓ z v) κ (sg (1 + l) * uj 0 q.1 q.2) * uk (fun t => ch (0, s) (eps 𝕜 (1 + l) * t)) q.1 * (md q.1 ^ (-(l : ℝ) / 2 - 1) : ℝ) ∂μ.prod (Measure.pi fun _ => μ) = Bh s
def St_cut : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR σ₀ H, IsSelfDualMeasure μ → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → ∀ (s₁ : ℂ) (ρ : ℝ), ∃ Hκ Bh : ℂ → ℂ,
  DifferentiableOn ℂ Hκ (Metric.ball 0 ρ) ∧ Differentiable ℂ Bh ∧ Bh s₁ ≠ 0 ∧ (∀ s₀ ∈ Metric.ball (0 : ℂ) ρ, ∀ m, (∀ v, iteratedDeriv m (H 0 v) s₀ = 0) → iteratedDeriv m Hκ s₀ = 0) ∧
  ∀ s : ℂ, s - (l : ℂ) / 2 ∈ Metric.ball (0 : ℂ) ρ → Hκ (s - (l : ℂ) / 2) * UnitsMellinTransform μ kL (0, s) = ReciprocalGammaProduct 𝕜 l p p' (0, s - (l : ℂ) / 2) * Bh s * UnitsMellinTransform μ kR (0, s)

end GeneralLinearForms.ArchimedeanModels
