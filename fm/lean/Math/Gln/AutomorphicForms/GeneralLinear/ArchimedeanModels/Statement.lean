import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Defs
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Background.TrivialFieldClass

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def ClosedInvariantSpaceEqOfOrthogonal : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 𝒰₀ : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsClosedInvariantFormSpace f M 𝒰 → IsClosedInvariantFormSpace f M 𝒰₀ → 𝒰₀ ≤ 𝒰 →
  (∀ v ∈ 𝒰, (∀ u ∈ 𝒰₀, ip (v : G k f.n → ℂ) u = 0) → v = 0) → 𝒰₀ = 𝒰
def PrincipalSeriesModelExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (c : ℤ)
  (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsSelfDualMeasure μ → (c = 1 ∨ c = -1) → IsClosedInvariantFormSpace f M 𝒰 → 𝒰 ≠ ⊥ → ∃ L, IsArchimedeanParameterList μ A f L ∧ HasPrincipalSeriesWhittakerModel μ A c L 𝒰
def CuspFormAdmissibility : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒯 : Submodule ℂ (GL (Fin f.n) (EE k) → ℂ)), FiniteDimensional ℂ 𝒯 →
  ∀ 𝒴 : Submodule ℂ (G k f.n → ℂ), (∀ v ∈ 𝒴, (v = 0 ∨ InCuspidalClass f v) ∧ Lev Set.univ M v ∧ ∀ g : G k f.n, ∃ θ ∈ 𝒯, ∀ o : GL (Fin f.n) (EE k), transposeInverse₃ o = o → v (g * jE o) = θ o) → FiniteDimensional ℂ 𝒴
def GodementJacquetEntireQuotient : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) (L : (k →+* ℂ) → List CharacterEntry), IsArchimedeanParameterList volume A f L → Pure f →
  ∀ (τ : k →+* ℂ) (q : ℂ[X]) (l l' : ℂ → ℂ), q ≠ 0 → ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips l → ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips l' →
  (∀ s, ((L τ : Multiset CharacterEntry).map fun x => iL ℝ (x.1, s + x.2)).prod = q.eval s * l s ∧ ((L τ : Multiset CharacterEntry).map fun x => iR ℝ (x.1, s + x.2)).prod = q.eval s * l' s) → (∀ s, ¬ (l s = 0 ∧ l' s = 0)) →
  ∀ Ψ ∈ PolynomialGaussianFunctions f.n, Ent volume (jA A τ) Ψ f.φ l

end GeneralLinearForms.ArchimedeanModels
