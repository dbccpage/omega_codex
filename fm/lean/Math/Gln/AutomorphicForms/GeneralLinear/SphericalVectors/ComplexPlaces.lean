import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ComplexPlaces

def IsUnitaryFixedAt₂ {K : Type} [Field K] [NumberField K] (τ : K →+* ℂ) (f : Form K) : Prop := ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : K, e (algebraMap K _ x) = τ x) →
  ∀ o : GL (Fin f.n) ℂ, o.val * o.val.conjTranspose = 1 → ∀ g, f.φ (g * infinitePlaceEmbedding _ e o) = f.φ g

def UnitaryFixedVectorCriterion : Prop := ∀ (n : ℕ) (L : List CharacterEntry), ∀ f₀ ∈ NormalisedPrincipalSeries (𝕜 := ℂ) (n := n) L, FxK (MonoidHom.id _) f₀ → (f₀ 1 = 0 → f₀ = 0) ∧ (f₀ 1 ≠ 0 → ∀ i : Fin n, (L.getD i 0).1 = 0)
def St_unC : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)), ArU A' → ∀ (τ : K →+* ℂ) (f : Form K), IsUnitaryFixedAt₂ τ f → FxK (jA A' (InfinitePlace.mk τ)) f.φ

end GeneralLinearForms.SphericalVectors
