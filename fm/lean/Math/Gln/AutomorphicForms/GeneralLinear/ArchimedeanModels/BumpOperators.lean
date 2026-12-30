import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AnnihilatingKernels

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def IsCuspidalWithRealCentralCharacter {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (M : (Ad k)ˣ) (u : ℝ) (φ : AdelicBoundedContinuous k n) : Prop := IsCuspidalFunction₂ φ ∧ Lev Set.univ M φ ∧ ∀ x g, φ (blockScalarDiagonal n (zr k x) * g) = exp (-(u * x) * I) * φ g

def BumpOperatorPreservesCuspidalSpace : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ) (u : ℝ) (i : ι) (β : Mx n 𝕜 → ℝ), μ.IsAddHaarMeasure → 0 < n → IsSymmetricBumpKernel β → ∀ φ : AdelicBoundedContinuous k n, IsCuspidalWithRealCentralCharacter M u φ → ∃ φ' : AdelicBoundedContinuous k n, IsCuspidalWithRealCentralCharacter M u φ' ∧ (φ' : G k n → ℂ) = cJ μ A i (fun x => (β x.val : ℂ)) φ
def BumpOperatorsCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ) (u : ℝ) (i i' : ι) (β β' : Mx n 𝕜 → ℝ), μ.IsAddHaarMeasure → i ≠ i' → IsSymmetricBumpKernel β → IsSymmetricBumpKernel β' → ∀ φ : AdelicBoundedContinuous k n,
  cJ μ A i (fun x => (β x.val : ℂ)) (cJ μ A i' (fun x => (β' x.val : ℂ)) φ) = cJ μ A i' (fun x => (β' x.val : ℂ)) (cJ μ A i (fun x => (β x.val : ℂ)) φ)
def St_adE : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ) (u : ℝ) (β : ι → Mx n 𝕜 → ℝ), μ.IsAddHaarMeasure → 0 < n → (∀ i, IsSymmetricBumpKernel (β i)) → ∀ c : ℂ, c ≠ 0 → FiniteDimensional ℂ (Submodule.span ℂ {φ : AdelicBoundedContinuous k n | IsCuspidalWithRealCentralCharacter M u φ ∧ archKernelOperatorProd μ A β φ = c • (φ : G k n → ℂ)})

end GeneralLinearForms.ArchimedeanModels
