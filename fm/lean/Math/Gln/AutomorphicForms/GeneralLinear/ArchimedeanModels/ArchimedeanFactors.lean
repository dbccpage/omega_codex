import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SpinorDefinitions GeneralLinearForms.ArchimedeanWhittaker

def St_bTs : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (Ψ : ι → 𝓢(GodementJacquet.Mx n 𝕜, ℂ)), (∀ i, HasCompactSupport (Ψ i)) →
  ContDiff ℝ (⊤ : ℕ∞) (bT A fun i => Ψ i) ∧ HasCompactSupport (bT A fun i => Ψ i)
def ArchimedeanZetaFactorIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (T : Finset (Pl k)), μ.IsAddHaarMeasure → IsModulus₂ T M → IsClosedInvariantFormSpace f M 𝒰 → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ Ψ : ι → GodementJacquet.Mx f.n 𝕜 → ℂ, (∀ i, Continuous (Ψ i)) → ∀ φ ∈ 𝒰, ∀ s w : ℂ, w = s + (f.n - 1) / 2 →
  LocalZetaFunction.A0 M (bT A Ψ) φ w = c₀ * ArchimedeanZetaIntegral₃ μ Ψ (fun x => GodementJacquet.ip (fun g => φ (g * pj A x)) φ) s
def DualArchimedeanZetaFactorIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (T : Finset (Pl k)), IsSelfDualMeasure μ → IsModulus₂ T M → IsClosedInvariantFormSpace f M 𝒰 → ∃ c₂ : ℂ, c₂ ≠ 0 ∧ ∀ (μ' : ∀ u : Pl k, Measure (u.adicCompletion k)) (Ψ : ι → 𝓢(GodementJacquet.Mx f.n 𝕜, ℂ)), ∀ φ ∈ 𝒰, ∀ s w : ℂ, w = s + (f.n - 1) / 2 →
  LocalZetaFunction.B0 ∅ M μ' (tE (bT A fun i => Ψ i)) φ w = c₂ * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ) s

end GeneralLinearForms.ArchimedeanModels
