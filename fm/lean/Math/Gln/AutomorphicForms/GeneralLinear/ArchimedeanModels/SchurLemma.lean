import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelOperators
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.WeakEquations
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegralsDefs
import Gln.AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters GeneralLinearForms.ArchimedeanWhittakerIntegrals
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def pj (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → GL (Fin n) 𝕜) : G k n := ((Finset.univ : Finset ι).toList.map fun i => jA A i (x i)).prod
def ZIi [MeasurableSpace 𝕜] (Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (X : ι → Mx n 𝕜) : ℂ :=
  (∏ i, Ψ i (X i)) * (if h : ∀ i, IsUnit (of (X i)) then m fun i => (h i).unit else 0) * ∏ i, mp (of (X i)).det (s - ((n : ℂ) + 1) / 2)
def ArchimedeanZetaIntegral₃ [MeasurableSpace 𝕜] (μ : Measure 𝕜) (Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) : ℂ := ∫ X, ZIi Ψ m s X ∂Measure.pi fun _ : ι => muM μ n n

def SchurLemmaAtInfinitePlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), μ.IsAddHaarMeasure → IsClosedInvariantFormSpace f M 𝒰 → 𝒰 ≠ ⊥ → ∀ i : ι, ∃ φ ∈ 𝒰, φ ≠ 0 ∧ IsSmoothVector₃ φ ∧ ∃ ϰ : GL (Fin f.n) (RankinSelbergDefinitions.EE k) → ℂ, ∀ y, A.gI i y = 1 → ∀ x x' : GL (Fin f.n) 𝕜,
  ip (fun g => φ (g * jA A i x * jE y)) (fun g => φ (g * jA A i x')) = ϰ y * ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x')
def PoissonTwistedGodementJacquetEquation : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (M₀ : ℕ) (T : Finset (Pl k)) (a : Sys k), IsSelfDualMeasure μ → DeepCharacters.IsPlacesOverModulus M₀ T → Par f T a → IsModulus₂ T M → IsClosedInvariantFormSpace f M 𝒰 → (∀ v ∈ 𝒰, ∀ u ∉ T, Sat u v (a u)) → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M₀ ^ (2 * j)), Dch M₀ j χ →
  ∃ (c b : ℂ) (σ : ℝ), c ≠ 0 ∧ ∀ (Ψ : ι → 𝓢(Mx f.n 𝕜, ℂ)), ∀ v ∈ 𝒰, ∀ v' ∈ 𝒰, ∃ I : ℂ → ℂ, IsEntireBoundedInStrips I ∧ ∀ s : ℂ, σ < s.re → ∃ L L' : ℂ, LR T a (dc χ) s L ∧ LR T (iv a) (fun u => (dc χ u)⁻¹) s L' ∧
    Integrable (ZIi (fun i => Ψ i) (fun x => ip (fun g => v (g * pj A x)) v') s) (Measure.pi fun _ : ι => muM μ f.n f.n) ∧
    Integrable (ZIi (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => ip (fun g => v (g * (pj A x)⁻¹)) v') s) (Measure.pi fun _ : ι => muM μ f.n f.n) ∧
    I s = L * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (fun x => ip (fun g => v (g * pj A x)) v') s ∧ I (1 - s) = c * exp (b * s) * L' * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => ip (fun g => v (g * (pj A x)⁻¹)) v') s
def ExistsRadialKernelOfMellin : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (E : ℂ → ℂ), μ.IsAddHaarMeasure → IsEntireGaussianDecay E → ∃ κ : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity κ ∧ (∀ w t : 𝕜ˣ, ‖w.val‖ = 1 → κ (w * t) = κ t) ∧ ∀ s, UnitsMellinTransform μ κ (0, s) = E s
def FunctionalEquationAdelicTranslates : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (i : ι) (kL kR : 𝕜ˣ → ℂ) (v : G k n → ℂ), IsSelfDualMeasure μ →
  FEk μ (jA A i) kL kR v → ∀ g' : G k n, FEk μ (jA A i) kL kR fun g => v (g * g')
def FunctionalEquationKernelsExist : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k), IsSelfDualMeasure μ → ∀ i : ι, ∃ kL kR : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity kL ∧ IsRapidDecayAtZeroAndInfinity kR ∧ (∃ s, UnitsMellinTransform μ kL (0, s) ≠ 0) ∧ (∃ s, UnitsMellinTransform μ kR (0, s) ≠ 0) ∧ ∀ v, InCuspidalClass f v → FEk μ (jA A i) kL kR v
def ClassInfinitesimalCharacterUnique : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k), IsSelfDualMeasure μ → ∃ p p' : ι → Multiset ℂ, ∀ v, InCuspidalClass f v → IsSmoothAtInfinity₄ A v → ∀ i, InfAt (jA A i) v (p i) ∧ ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter (jA A i) v (p' i)

end GeneralLinearForms.ArchimedeanModels
