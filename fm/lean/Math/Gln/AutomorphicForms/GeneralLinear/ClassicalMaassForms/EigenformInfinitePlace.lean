import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliEigenvalue

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def KernelsAnnihilateTranslates {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) {n : ℕ} (i : ι) (𝓕 : Set (GL (Fin n) 𝕜 → ℂ)) (φ : G k n → ℂ) : Prop :=
  ∀ F ∈ 𝓕, ∀ g' g, ArchimedeanModels.cJ μ A i F (fun y => φ (y * g')) g = 0

def AnnihilatedVectorsGoodSpace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (i : ι) (𝓕 : Set (GL (Fin n) 𝕜 → ℂ)), μ.IsAddHaarMeasure → (∀ F ∈ 𝓕, ArchimedeanModels.IsRapidlyIntegrableKernel μ F) →
  ∃ P : Submodule ℂ (AdelicBoundedContinuous k n), Good P ∧ ∀ w : AdelicBoundedContinuous k n, w ∈ P ↔ KernelsAnnihilateTranslates μ A i 𝓕 w
def St_Ewk : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (i : ι) (l : Multiset ℂ), μ.IsAddHaarMeasure → ∃ 𝓕 : Set (GL (Fin n) 𝕜 → ℂ), (∀ F ∈ 𝓕, ArchimedeanModels.IsRapidlyIntegrableKernel μ F ∧ ArchimedeanModels.IsRapidlyIntegrableKernel μ fun x => conj (F x)) ∧
  (∀ φ : G k n → ℂ, InfAt (jA A i) φ l → KernelsAnnihilateTranslates μ A i 𝓕 φ) ∧ ∀ φ : G k n → ℂ, l.card = n → SmoothAt (jA A i) φ → (∀ F ∈ 𝓕, ∀ g, ArchimedeanModels.cJ μ A i F φ g = 0) → InfAt (jA A i) φ l
def EigenformOfArchimedeanKernels : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (i : ι) (𝓕 : Set (GL (Fin f.n) 𝕜 → ℂ)) (T : Finset (Pl k)) (a : Pl k → Multiset ℂ), μ.IsAddHaarMeasure → (∀ F ∈ 𝓕, ArchimedeanModels.IsRapidlyIntegrableKernel μ F) → KernelsAnnihilateTranslates μ A i 𝓕 f.φ → SatOn T f a →
  ∃ (w₁ : G k f.n → ℂ) (h : IsCuspForm w₁) (S : Finset (Pl k)) (b : Pl k → Multiset ℂ) (M : (Ad k)ˣ) (u : ℝ), IsUnramifiedEigenformExtending f T a w₁ h S b M u ∧ ∀ v, InCuspidalClass ⟨f.n, f.pos, w₁, h⟩ v → ∀ F ∈ 𝓕, ∀ g, ArchimedeanModels.cJ μ A i F v g = 0
def InfinitesimalCharacterAtRealPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ) (τ : k →+* ℂ) (j : GL (Fin n) ℝ →* G k n), (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, j = infinitePlaceEmbedding _ e) →
  (∃ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, j = infinitePlaceEmbedding _ e) ∧ ∀ (φ : G k n → ℂ) (l : Multiset ℂ), HasInfinitesimalCharacter τ φ l ↔ InfAt j φ l

def CompactMeanOfCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (i : ι) (M : (Ad k)ˣ) (w g₀ : G k n → ℂ), 0 < n → NuK ν → IsBoundedAutomorphicScalarFixed w → SphericalVectors.FxK (jA A i) w →
  IsCuspForm g₀ → IsPositiveScalarInvariant g₀ → Lev Set.univ M g₀ → ip w g₀ ≠ 0 → IsCuspForm (SphericalVectors.mK ν (jA A i) g₀) ∧ SphericalVectors.FxK (jA A i) (SphericalVectors.mK ν (jA A i) g₀) ∧ Lev Set.univ M (SphericalVectors.mK ν (jA A i) g₀) ∧ ∀ u b, Sat u g₀ b → Sat u (SphericalVectors.mK ν (jA A i) g₀) b
def EigenformClassAtRealPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k ℝ ι) (i : ι) (f : Form k) (T : Finset (Pl k)) (a : Pl k → Multiset ℂ) (w₁ : G k f.n → ℂ) (h : IsCuspForm w₁) (S : Finset (Pl k)) (b : Pl k → Multiset ℂ) (M : (Ad k)ˣ) (u : ℝ),
  IsUnramifiedEigenformExtending f T a w₁ h S b M u → SphericalVectors.FxK (jA A i) f.φ → ∃ v, InCuspidalClass ⟨f.n, f.pos, w₁, h⟩ v ∧ SphericalVectors.FxK (jA A i) v ∧ ∀ x ∉ S, Sat x v (b x)
def SmoothingAtRealPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (g : Form k) (v : G k g.n → ℂ), InCuspidalClass g v → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) v →
  ∃ v', InCuspidalClass g v' ∧ IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) v' ∧ SmoothAt (infinitePlaceEmbedding _ e) v' ∧ ∀ u b, Sat u v b → Sat u v' b
def TotallyRealSphericalEigenform : Prop := LastEigR

end GeneralLinearForms.ClassicalMaassForms
