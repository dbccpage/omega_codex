import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def MellinDerivativeUnderIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜ˣ → ℂ) (m : ℕ) (s₀ : ℂ), μ.IsAddHaarMeasure → IsRapidDecayAtZeroAndInfinity c → IUc μ (fun a => c a * ((-(Real.log (md a.val) : ℂ)) ^ m / ch (0, s₀) a)) ∧
  iteratedDeriv m (fun s => UnitsMellinTransform μ c (0, s)) s₀ = UnitsIntegral μ fun a => c a * ((-(Real.log (md a.val) : ℂ)) ^ m / ch (0, s₀) a)
def ModerateGrowthSplitting : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (χ : 𝕜ˣ → ℂ) (M : ℕ) (C : ℝ), Continuous χ → (∀ t, ‖χ t‖ ≤ C * (md t.val + (md t.val)⁻¹) ^ M) → ∃ χ₁ χ₂ : 𝕜ˣ → ℂ, ArchimedeanWhittakerIntegrals.IsRapidDecayAtInfinity χ₁ ∧ ArchimedeanWhittakerIntegrals.IsRapidDecayAtInfinity (fun a => χ₂ a⁻¹) ∧ ∀ a, χ₁ a + χ₂ a = χ a
def SchwartzDetKernelIntegrable : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (Φ : 𝓢(Mx n 𝕜, ℂ)) (K : 𝕜ˣ → ℂ) (ρ : ℝ), μ.IsAddHaarMeasure → ArchimedeanWhittakerIntegrals.IsRapidDecayAtInfinity (fun t => K t⁻¹) →
  IsRapidlyIntegrableKernel μ fun x : GL (Fin n) 𝕜 => Φ x.val * K (dt x) * (md (dt x).val ^ ρ : ℝ)
def MellinKernelFubini : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (X : Type) [MeasurableSpace X] (α : Measure X) [SFinite α] (l : X → 𝕜ˣ) (u : X → ℂ) (k A : 𝕜ˣ → ℂ) (σ₀ : ℝ), Measurable l → IsRapidDecayAtZeroAndInfinity k → ArchimedeanWhittakerIntegrals.IsRapidDecayAtInfinity A →
  (∀ σ : ℝ, σ₀ < σ → Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α) → Integrable (fun x => u x * UnitsIntegral μ fun a => A a * k (a * l x)) α ∧ IUc μ (fun a => A a * ∫ x, u x * k (a * l x) ∂α) ∧
  ∫ x, u x * UnitsIntegral μ (fun a => A a * k (a * l x)) ∂α = UnitsIntegral μ fun a => A a * ∫ x, u x * k (a * l x) ∂α

end GeneralLinearForms.ArchimedeanModels
