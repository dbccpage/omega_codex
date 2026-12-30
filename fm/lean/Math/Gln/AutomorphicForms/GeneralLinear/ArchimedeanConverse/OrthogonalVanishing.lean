import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def Ety (X : Subgroup (G k m)) (χ : G k m → ℂ) (F : G k m → ℂ) : Prop := ∀ x ∈ X, ∀ g, F (g * x) = χ x * F g
structure Chr (X : Subgroup (G k m)) (χ : G k m → ℂ) (M₀ : (Ad k)ˣ) : Prop where
  fin : ∀ x ∈ X, glInfiniteComponent x = 1 ∧ ∀ v, gv v x ∈ KO v m
  lev : ∀ y, Near Set.univ 0 M₀ y → y ∈ X ∧ χ y = 1
  mul : ∀ x ∈ X, ∀ y ∈ X, χ (x * y) = χ x * χ y
  abs : ∀ x ∈ X, ‖χ x‖ = 1
def IsUniformlyContinuousFormOfType (f : Form k) (M : (Ad k)ˣ) (X : Subgroup (G k f.n)) (χ : G k f.n → ℂ) (v : AdelicBoundedContinuous k f.n) : Prop :=
  (v = 0 ∨ InCuspidalClass f v) ∧ Lev Set.univ M v ∧ Continuous (fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) v) ∧ Ety X (fun x => (χ x)⁻¹) v
def WhittakerFactorisation₂ [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (L : (k →+* ℂ) → List CharacterEntry) (v : G k m → ℂ) (κ : G k m → ℂ) (F : (k →+* ℂ) → GL (Fin m) ℝ → ℂ) : Prop :=
  (∀ τ, F τ ∈ NormalisedPrincipalSeries (L τ)) ∧ WhittakerFactorsAtInfinity A (-1) v κ fun τ => Wf volume (-1) (L τ) (F τ)
def MdK [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (L : (k →+* ℂ) → List CharacterEntry) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k m)) (κ : G k m → ℂ) : Prop :=
  ∀ F : (k →+* ℂ) → GL (Fin m) ℝ → ℂ, (∀ τ, F τ ∈ NormalisedPrincipalSeries (L τ)) → ∃ v ∈ 𝒰, IsSmoothVector₃ v ∧ IsSmoothAtInfinity₄ A v ∧ WhittakerFactorisation₂ A L v κ F

def SphericalSatakeParametersAgree : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (u : Pl k) (f : Form k), ∃ β : Multiset ℂ, (0 : ℂ) ∉ β ∧
  ∀ φ, InCuspidalClass f φ → (∀ x ∈ KO u f.n, ∀ g, φ (g * finitePlaceEmbedding u x) = φ g) → Sat u φ β
def ClosedStableFunctionSpace : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (f : Form k) M X χ M₀, Chr X χ M₀ → ∃ 𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n), IsClosedInvariantFormSpace f M 𝒰 ∧ ∀ v, v ∈ 𝒰 ↔ IsUniformlyContinuousFormOfType f M X χ v
def PureFormNonzeroIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (h0 : 0 < m) (D : G k m → ℂ) X χ M₀ φ hφ (a b : ℝ), Chr X χ M₀ → Continuous D → IsInvariantRationalUnipotentFromRow m D → IntegrableOnDetBands D → Ety X χ D →
  Pure ⟨m, h0, φ, hφ⟩ → bd (fun h => D h * φ h) a b ≠ 0 → ∃ M v, IsUniformlyContinuousFormOfType ⟨m, h0, φ, hφ⟩ M X χ v ∧ bd (fun h => D h * v h) a b ≠ 0
def BandIntegralVanishing : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) (D : G k f.n → ℂ) M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), Continuous D → IsInvariantRationalUnipotentFromRow f.n D → IntegrableOnDetBands D → IsClosedInvariantFormSpace f M 𝒰 →
  (∀ (𝒰' : Submodule ℂ (AdelicBoundedContinuous k f.n)) L, 𝒰' ≤ 𝒰 → IsClosedInvariantFormSpace f M 𝒰' → IsArchimedeanParameterList volume A f L → HasPrincipalSeriesWhittakerModel volume A (-1) L 𝒰' → ∀ κ, MdK A L 𝒰' κ → ∀ v ∈ 𝒰', ∀ F, WhittakerFactorisation₂ A L v κ F → ∀ a b, bd (fun h => D h * v h) a b = 0) →
  ∀ v ∈ 𝒰, ∀ a b, bd (fun h => D h * v h) a b = 0
def St_AB : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (h0 : 0 < m) (D : G k m → ℂ) X χ M₀, Chr X χ M₀ → Continuous D → IsCuspidalFunction₂ D → IntegrableOnDetBands D → Ety X χ D →
  (∀ φ hφ M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k m)) L, IsClosedInvariantFormSpace ⟨m, h0, φ, hφ⟩ M 𝒰 → (∀ v ∈ 𝒰, Ety X (fun x => (χ x)⁻¹) v) → IsArchimedeanParameterList volume A ⟨m, h0, φ, hφ⟩ L → HasPrincipalSeriesWhittakerModel volume A (-1) L 𝒰 → ∀ κ, MdK A L 𝒰 κ → ∀ v ∈ 𝒰, ∀ F, WhittakerFactorisation₂ A L v κ F →
    ∀ a b, bd (fun h => D h * v h) a b = 0) → D = 0

end GeneralLinearForms.ArchimedeanConverse
