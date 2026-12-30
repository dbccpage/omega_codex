import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SchurLemma
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GammaMultiplicativity

def MatrixCoefficientProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∀ (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (L : ι → List CharacterEntry), IsClosedInvariantFormSpace f M 𝒰 → IsArchimedeanParameterList μ A f L → (∀ x : ι → GL (Fin f.n) 𝕜, (pj A x)⁻¹ = pj A x⁻¹) ∧ pj A (1 : ι → GL (Fin f.n) 𝕜) = 1 ∧
  (∀ v ∈ 𝒰, v ≠ 0 → ip (v : G k f.n → ℂ) v ≠ 0) ∧ ∀ v ∈ 𝒰, ∀ v' ∈ 𝒰, Continuous (fun x : ι → GL (Fin f.n) 𝕜 => ip (fun g => v (g * pj A x)) v') ∧
    (∃ C, ∀ x : ι → GL (Fin f.n) 𝕜, ‖ip (fun g => v (g * pj A x)) v'‖ ≤ C) ∧ ∀ i, GG μ (MonoidHom.mulSingle (fun _ : ι => GL (Fin f.n) 𝕜) i) (L i) (fun x => ip (fun g => v (g * pj A x)) v')
def InfinitePlacesFunctionalEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (n : ℕ) (L : ι → List CharacterEntry) (m : (ι → GL (Fin n) 𝕜) → ℂ), IsSelfDualMeasure μ → Continuous m → (∃ C, ∀ x, ‖m x‖ ≤ C) →
  (∀ i, GG μ (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i) (L i) m) → ∃ σ₁ : ℝ, ∀ Ψ : ι → 𝓢(Mx n 𝕜, ℂ), (∀ i, Cpt (Ψ i)) → ∀ s : ℂ, s.re < -σ₁ →
    (∏ i, GaussianGammaProductLeft 𝕜 (L i) s) * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) m s = (∏ i, GaussianGammaProductRight 𝕜 (L i) s) * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => m x⁻¹) (1 - s)
def CompactSupportZetaEntireNonzero : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (n : ℕ) (m : (ι → GL (Fin n) 𝕜) → ℂ), μ.IsAddHaarMeasure → Continuous m →
  (∀ Ψ : ι → Mx n 𝕜 → ℂ, (∀ i, Cpt (Ψ i)) → Differentiable ℂ (ArchimedeanZetaIntegral₃ μ Ψ m)) ∧
  (m 1 ≠ 0 → ∀ s₀ : ℂ, ∃ Ψ : ι → 𝓢(Mx n 𝕜, ℂ), (∀ i, Cpt (Ψ i)) ∧ (∀ i, Cpt fun x => Ψ i (-x)) ∧ ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) m s₀ ≠ 0)
def TwistedEulerProductEntireProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (T : Finset (Pl k)) (a : Sys k) (e : Pl k → ℂ) (H H' : ℂ → ℂ) (σ : ℝ), Par f T a → (∀ u, ‖e u‖ ≤ 1 ∧ ‖(e u)⁻¹‖ ≤ 1) →
  Differentiable ℂ H → Differentiable ℂ H' → (∀ s : ℂ, σ < s.re → LR T a e s (H s) ∧ LR T (iv a) (fun u => (e u)⁻¹) s (H' s)) →
  IsEuler T (fun v => eulerFactorPolynomial ((a v).map (· * e v))) H ∧ IsEuler T (fun v => eulerFactorPolynomial ((a v).map fun z => (z * e v)⁻¹)) H'

end GeneralLinearForms.ArchimedeanParameters
