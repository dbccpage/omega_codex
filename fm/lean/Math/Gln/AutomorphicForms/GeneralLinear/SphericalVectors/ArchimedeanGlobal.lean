import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal
import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SelfDualMeasures
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.VectorWithLevel
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.ArchimedeanConvolution
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def ArchimedeanWeightedMeanProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (i : ι), 0 < n → NuK ν →
  ∀ (F : G k n → ℂ) (C : ℝ), Continuous F → (∀ g, ‖F g‖ ≤ C) → Continuous (mK ν (jA A i) F) ∧ (∀ g, ‖mK ν (jA A i) F g‖ ≤ 2 * C) ∧ FxK (jA A i) (mK ν (jA A i) F) ∧ (IsCuspidalFunction₂ F → IsCuspidalFunction₂ (mK ν (jA A i) F)) ∧
    ∀ (c : k) p g, co c p (mK ν (jA A i) F) g = ∫ o, bK o * co c p F (g * jA A i o) ∂ν
def WeightedMeanScalarProduct : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (ν : Measure (GL (Fin f.n) 𝕜)) (i : ι) (v φ : G k f.n → ℂ) (x : G k f.n),
  NuK ν → InCuspidalClass f v → InCuspidalClass f φ → FxK (jA A i) φ → ip (mK ν (jA A i) fun g => v (g * x)) φ = (∫ o, bK o ∂ν) * ip (fun g => v (g * x)) φ
def PureTensorWhittakerAtPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (c : ℤ) (v κ : G k n → ℂ) (W : ι → GL (Fin n) 𝕜 → ℂ) (i : ι), WhittakerFactorsAtInfinity A c v κ W →
  ∀ x g : G k n, ∃ e : ℂ, ∀ o : GL (Fin n) 𝕜, co (c : k) 0 v (g * jA A i o * x) = e * W i (gA A i g * o * gA A i x)
def St_spA : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n))
  (L : ι → List CharacterEntry) (i : ι) (φ : G k f.n → ℂ), IsSelfDualMeasure μ → IsClosedInvariantFormSpace f M 𝒰 → HasPrincipalSeriesWhittakerModel μ A 1 L 𝒰 → InCuspidalClass f φ → FxK (jA A i) φ → FxL μ f.n (L i)
def RealSphericalFormModel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (μ : Measure ℝ) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k ℝ ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n))
  (L : ι → List CharacterEntry) (i : ι) (φ : G k f.n → ℂ), IsSelfDualMeasure μ → IsClosedInvariantFormSpace f M 𝒰 → HasPrincipalSeriesWhittakerModel μ A 1 L 𝒰 → (L i).length = f.n → InCuspidalClass f φ → FxK (jA A i) φ → ∀ x ∈ L i, -1 / 2 < x.2.re
def FixedFormOfSomeLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (i : ι), Eigen f → FxK (jA A i) f.φ →
  ∃ v₀ : G k f.n → ℂ, InCuspidalClass f v₀ ∧ FxK (jA A i) v₀
def ExponentConjugationSymmetry : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (f : Form k) (L : ι → List CharacterEntry), IsSelfDualMeasure μ → Eigen f → IsArchimedeanParameterList μ A f L →
  ∀ w, ((L w : Multiset CharacterEntry).map (rA 𝕜)).map (fun z => -conj z) = (L w : Multiset CharacterEntry).map (rB 𝕜)
def St_sph : Prop := LastSph

end GeneralLinearForms.SphericalVectors
