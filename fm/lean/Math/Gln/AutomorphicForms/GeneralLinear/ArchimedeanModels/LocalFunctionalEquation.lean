import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.JointContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters GeneralLinearForms.ArchimedeanWhittakerIntegrals

def PoissonGodementJacquetEquationNonzeroL : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (M₀ : ℕ) (T : Finset (Pl k)) (a : Sys k), IsSelfDualMeasure μ → DeepCharacters.IsPlacesOverModulus M₀ T → Par f T a → IsModulus₂ T M → IsClosedInvariantFormSpace f M 𝒰 → (∀ v ∈ 𝒰, ∀ u ∉ T, Sat u v (a u)) → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M₀ ^ (2 * j)), Dch M₀ j χ →
  ∃ (c b : ℂ) (σ : ℝ), c ≠ 0 ∧ ∀ (Ψ : ι → 𝓢(Mx f.n 𝕜, ℂ)), ∀ v ∈ 𝒰, ∀ v' ∈ 𝒰, ∃ I : ℂ → ℂ, IsEntireBoundedInStrips I ∧ ∀ s : ℂ, σ < s.re → ∃ L L' : ℂ, LR T a (dc χ) s L ∧ L ≠ 0 ∧ LR T (iv a) (fun u => (dc χ u)⁻¹) s L' ∧
    Integrable (ZIi (fun i => Ψ i) (fun x => ip (fun g => v (g * pj A x)) v') s) (Measure.pi fun _ : ι => muM μ f.n f.n) ∧
    Integrable (ZIi (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => ip (fun g => v (g * (pj A x)⁻¹)) v') s) (Measure.pi fun _ : ι => muM μ f.n f.n) ∧
    I s = L * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (fun x => ip (fun g => v (g * pj A x)) v') s ∧ I (1 - s) = c * exp (b * s) * L' * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => ip (fun g => v (g * (pj A x)⁻¹)) v') s
def LocalEquationFromGlobalQuotient : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (i : ι) (φ : AdelicBoundedContinuous k f.n) (ϰ : GL (Fin f.n) (RankinSelbergDefinitions.EE k) → ℂ) (M₀ : ℕ) (T : Finset (Pl k)) (a : Sys k), IsSelfDualMeasure μ → DeepCharacters.IsPlacesOverModulus M₀ T → Par f T a → IsModulus₂ T M → (∀ v ∈ 𝒰, ∀ u ∉ T, Sat u v (a u)) → IsClosedInvariantFormSpace f M 𝒰 → φ ∈ 𝒰 → φ ≠ 0 →
  (∀ y, A.gI i y = 1 → ∀ x x' : GL (Fin f.n) 𝕜, ip (fun g => φ (g * jA A i x * jE y)) (fun g => φ (g * jA A i x')) = ϰ y * ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x')) →
  ∃ (D N : ℂ → ℂ) (σ : ℝ), (∃ s, σ < s.re ∧ D s ≠ 0) ∧ (∃ s, σ < s.re ∧ N s ≠ 0) ∧ ∀ (Ψ : 𝓢(Mx f.n 𝕜, ℂ)) (x₀ x' : GL (Fin f.n) 𝕜), ∃ I : ℂ → ℂ, IsEntireBoundedInStrips I ∧ ∀ s : ℂ, σ < s.re →
    I s = D s * GodementJacquetIntegralLeft μ (MonoidHom.id _) (fun x => ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x')) Ψ (0, s) x₀ ∧
    I (1 - s) = N s * GodementJacquetIntegralRight μ (MonoidHom.id _) (fun x => ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x')) (MatrixFourierTransform₂ μ Ψ) (0, 1 - s) x₀
def LocalEquationFromGlobalKernels : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (i : ι) (φ : AdelicBoundedContinuous k f.n) (ϰ : GL (Fin f.n) (RankinSelbergDefinitions.EE k) → ℂ) (M₀ : ℕ) (T : Finset (Pl k)) (a : Sys k), IsSelfDualMeasure μ → DeepCharacters.IsPlacesOverModulus M₀ T → Par f T a → IsModulus₂ T M → (∀ v ∈ 𝒰, ∀ u ∉ T, Sat u v (a u)) → IsClosedInvariantFormSpace f M 𝒰 → φ ∈ 𝒰 → φ ≠ 0 →
  (∀ y, A.gI i y = 1 → ∀ x x' : GL (Fin f.n) 𝕜, ip (fun g => φ (g * jA A i x * jE y)) (fun g => φ (g * jA A i x')) = ϰ y * ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x')) →
  ∃ kL kR : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity kL ∧ IsRapidDecayAtZeroAndInfinity kR ∧ (∃ s, UnitsMellinTransform μ kL (0, s) ≠ 0) ∧ (∃ s, UnitsMellinTransform μ kR (0, s) ≠ 0) ∧ FEk μ (jA A i) kL kR φ
def DeepCharacterPlaceSetExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)), ∃ (M₀ : ℕ) (T : Finset (Pl k)), DeepCharacters.IsPlacesOverModulus M₀ T ∧ S ⊆ T

end GeneralLinearForms.ArchimedeanModels
