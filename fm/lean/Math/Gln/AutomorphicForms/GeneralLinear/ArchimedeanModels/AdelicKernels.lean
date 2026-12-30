import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def LevelKernelWithSmallSupportExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (M : (Ad k)ˣ), ∀ U ∈ 𝓝 (1 : GL (Fin n) (RankinSelbergDefinitions.EE k)), ∃ α : G k n → ℝ, KernelsHeckeCharacters.Ker M α ∧ ∀ y, α y ≠ 0 → glInfiniteComponent y ∈ U
def InvariantSpaceCommonCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsClosedInvariantFormSpace f M 𝒰 → ∃ u : ℝ, ∀ v ∈ 𝒰, IsCuspidalWithRealCentralCharacter M u v
def LevelConvolutionPreservesSpace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (α : G k f.n → ℝ), IsClosedInvariantFormSpace f M 𝒰 → KernelsHeckeCharacters.Ker M α → ∀ v ∈ 𝒰, ∃ v' ∈ 𝒰, (v' : G k f.n → ℂ) = cv α v
def LevelConvolutionSymmetric : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (α : G k f.n → ℝ), IsClosedInvariantFormSpace f M 𝒰 → KernelsHeckeCharacters.Ker M α → ∀ v ∈ 𝒰, ∀ w ∈ 𝒰, ip (cv α v) w = ip (v : G k f.n → ℂ) (cv α w)
def GodementBoundForLevelKernels : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (α : G k f.n → ℝ), IsClosedInvariantFormSpace f M 𝒰 → KernelsHeckeCharacters.Ker M α → ∃ C : ℝ, ∀ v ∈ 𝒰, ∀ g, ‖cv α v g‖ ≤ C * ∫ y, ‖v y‖ ∂mu0 k f.n
def LevelConvolutionUniformApproximation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsClosedInvariantFormSpace f M 𝒰 → ∀ v ∈ 𝒰, ∀ ε : ℝ, 0 < ε → ∃ (α : G k f.n → ℝ) (c : ℝ), KernelsHeckeCharacters.Ker M α ∧ ∀ g, ‖c * cv α v g - v g‖ ≤ ε
def LevelConvolutionRieszRepresentation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (α : G k f.n → ℝ), IsClosedInvariantFormSpace f M 𝒰 → KernelsHeckeCharacters.Ker M α → ∀ Λ : AdelicBoundedContinuous k f.n →ₗ[ℂ] ℂ, (∃ C : ℝ, ∀ b ∈ 𝒰, ‖Λ b‖ ^ 2 ≤ C * n2 (b : G k f.n → ℂ)) → ∃ p ∈ 𝒰, ∀ b ∈ 𝒰, ∀ b' : AdelicBoundedContinuous k f.n, (b' : G k f.n → ℂ) = cv α b → Λ b' = ip (b : G k f.n → ℂ) p

end GeneralLinearForms.ArchimedeanModels
