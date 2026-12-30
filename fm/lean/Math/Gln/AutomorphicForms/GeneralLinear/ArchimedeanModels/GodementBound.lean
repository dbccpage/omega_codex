import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.InvariantBumps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def cvC [AdeleTopologyProperties k] (α : G k n → ℂ) (F : G k n → ℂ) (g : G k n) : ℂ := ∫ y, α y * F (g * y) ∂Measure.haar
structure IsComplexLevelKernel (M : (Ad k)ˣ) (Kc : Set (G k n)) (N₀ : ℕ) (α : G k n → ℂ) : Prop where
  cont : Continuous α
  sup : ∀ y, α y ≠ 0 → y ∈ Kc
  lev : ∀ y x, Near Set.univ 0 M x → α (y * x) = α y
  fin : ∀ y, α y ≠ 0 → Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y)
  dif : ∃ C δ : ℝ, 0 < δ ∧ ∀ (x : GL (Fin n) (RankinSelbergDefinitions.EE k)) y, ‖x.val - 1‖ ≤ δ → ‖∑ j ∈ Finset.range (N₀ + 1), (-1 : ℂ) ^ j * (N₀.choose j : ℂ) * α ((jE x ^ j)⁻¹ * y)‖ ≤ C * ‖x.val - 1‖ ^ N₀

def GodementBoundForAdelicKernels : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (M : (Ad k)ˣ) (u : ℝ) (Kc : Set (G k n)), 0 < n → IsCompact Kc → ∃ N₀ : ℕ, ∀ α : G k n → ℂ, IsComplexLevelKernel M Kc N₀ α →
  ∃ C : ℝ, ∀ φ : AdelicBoundedContinuous k n, IsCuspidalWithRealCentralCharacter M u φ → ∀ g, ‖cvC α φ g‖ ≤ C * ∫ y, ‖φ y‖ ∂mu0 k n
def InfiniteKernelAsAdelicConvolution : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ) (ρ : ℝ), μ.IsAddHaarMeasure →
  ∃ Kc : Set (G k n), IsCompact Kc ∧ ∀ (N₀ : ℕ) (F : ι → GL (Fin n) 𝕜 → ℂ), (∀ i, IsCompactlySupportedContDiffKernel N₀ ρ (F i)) → ∃ (α : G k n → ℂ) (c : ℂ), IsComplexLevelKernel M Kc N₀ α ∧ ∀ φ : AdelicBoundedContinuous k n, Lev Set.univ M φ → complexKernelOperatorProd μ A F φ = c • cvC α φ
def GodementBoundForKernelsAtInfinity : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ) (u : ℝ) (ρ : ℝ), μ.IsAddHaarMeasure → 0 < n → ∃ N₀ : ℕ, ∀ F : ι → GL (Fin n) 𝕜 → ℂ, (∀ i, IsCompactlySupportedContDiffKernel N₀ ρ (F i)) → ∃ C : ℝ, ∀ φ : AdelicBoundedContinuous k n, IsCuspidalWithRealCentralCharacter M u φ → ∀ g, ‖complexKernelOperatorProd μ A F φ g‖ ≤ C * ∫ y, ‖φ y‖ ∂mu0 k n
def GodementBoundForBumpProducts : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ) (u : ℝ) (β : ι → Mx n 𝕜 → ℝ), μ.IsAddHaarMeasure → 0 < n → (∀ i, IsSymmetricBumpKernel (β i)) → ∃ C : ℝ, ∀ φ : AdelicBoundedContinuous k n, IsCuspidalWithRealCentralCharacter M u φ → ∀ g, ‖archKernelOperatorProd μ A β φ g‖ ≤ C * ∫ y, ‖φ y‖ ∂mu0 k n
def GroupIntegralInversionInvariant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (F : GL (Fin n) 𝕜 → ℂ), μ.IsAddHaarMeasure → GeneralLinearIntegral μ (fun x => F x⁻¹) = GeneralLinearIntegral μ F ∧ (IGc μ (fun x => F x⁻¹) ↔ IGc μ F)
def BumpOperatorSymmetric : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ) (u : ℝ) (i : ι) (β : Mx n 𝕜 → ℝ), μ.IsAddHaarMeasure → 0 < n → IsSymmetricBumpKernel β → ∀ φ ψ : AdelicBoundedContinuous k n, IsCuspidalWithRealCentralCharacter M u φ → IsCuspidalWithRealCentralCharacter M u ψ →
  ∫ g, cJ μ A i (fun x => (β x.val : ℂ)) φ g * conj (ψ g) ∂mu0 k n = ∫ g, φ g * conj (cJ μ A i (fun x => (β x.val : ℂ)) ψ g) ∂mu0 k n

end GeneralLinearForms.ArchimedeanModels
