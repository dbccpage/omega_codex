import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.ExponentsAdd
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.ArchimedeanParameterAxioms
import Gln.AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def GodementJacquetRamifiedTwist : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∀ (M : ℕ) (T : Finset (Pl k)) (f : Form k) (a : Sys k) (L : ι → List CharacterEntry), DeepCharacters.IsPlacesOverModulus M T → Par f T a → IsArchimedeanParameterList μ A f L → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M ^ (2 * j)), DeepCharacters.Dch M j χ →
  ∃ (H H' : ℂ → ℂ) (c b : ℂ), Differentiable ℂ H ∧ Differentiable ℂ H' ∧ c ≠ 0 ∧
    IsEuler T (fun v => eulerFactorPolynomial ((a v).map (· * DeepCharacters.dc χ v))) H ∧ IsEuler T (fun v => eulerFactorPolynomial ((a v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) H' ∧
    ∀ s, H s * ∏ i, GaussianGammaProductRight 𝕜 (L i) s = c * exp (b * s) * H' (1 - s) * ∏ i, GaussianGammaProductLeft 𝕜 (L i) s
def QuadraticCMExtensionExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), IsTotallyComplex K ∧ IsCMField K ∧ IsGalois F K ∧ Module.finrank F K = 2
def St_th : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], Theta F
structure PP {F K : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (μ : Measure ℝ) (Φ : Form K → InfinitePlace K → Multiset CharacterEntry)
    (π : (F →+* ℂ) ≃ InfinitePlace K) (P : Form F → (F →+* ℂ) → Multiset (ℤ × ℂ)) : Prop where
  p0 : ArchimedeanParameterAssignment P
  isl : ∀ f L τ, Eigen f → IsArchimedeanParameterList μ A f L → pR (P f τ) = (L τ : Multiset CharacterEntry).map Prod.snd
  lift : ∀ (f : Form F) (D : RealIsobaricSum K), Eigen f → (∀ᶠ w in cofinite, ∃ a, Sat (w.under (𝓞 F)) f.φ a ∧ D.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) → D.Unitary ∧ ∀ τ, P f τ = ∑ i, Φ (D.f i) (π τ)
def St_P : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ExponentsAdd → ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K]
  (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ) Φ, Module.finrank F K = 2 → IsSelfDualMeasure μ → IsSelfDualMeasure μ' →
  (∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e) → ComplexPlaceParameterProperties A' μ' Φ → ∃ π P, PP A μ Φ π P

end GeneralLinearForms.ArchimedeanParameters
