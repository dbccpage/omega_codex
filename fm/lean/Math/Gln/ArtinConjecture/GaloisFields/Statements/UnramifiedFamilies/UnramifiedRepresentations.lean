import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SymmetricMeasurability
import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.URep2
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section defs
variable {k : Type} [Field k] [NumberField k]
def IsUnramifiedCharWithValue (w : RamanujanSelberg.Pl k) (c : (LocalCorrespondence.lf w).Kˣ →* ℂˣ) (u : ℂ) : Prop :=
  (∀ z : (LocalCorrespondence.lf w).Kˣ, ‖(z : (LocalCorrespondence.lf w).K)‖ = 1 → c z = 1) ∧ ∀ ϖ : (LocalCorrespondence.lf w).Kˣ, RamanujanSelberg.Unif w ϖ → ((c ϖ : ℂˣ) : ℂ) = u
def IsUnramifiedCharFamily (w : RamanujanSelberg.Pl k) {N : ℕ} (e : Fin N → ℂ) (χ : Fin N → LocalCorrespondence.Irr (LocalCorrespondence.lf w) 1) : Prop :=
  ∀ i, ∃ c, IsUnramifiedCharWithValue w c (e i) ∧ (χ i).IsCentralCharacter c
end defs

def URepSt2 : Prop := LocalCorrespondence.LLC → ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ e : Fin N → ℂ, (∀ i, ‖e i‖ = 1) → ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N,
    IsUnramifiedWithPowerSums σ (fun m => ∑ i, e i ^ m) ∧
    (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r (LocalCorrespondence.lf w) N σ).IsTemperedParameter) ∧
    σ.Generic ∧ ∃ v, IsSphericalHeckeEigenvector₃ w σ e v

def UnramifiedCharactersExist : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ) (e : Fin N → ℂ), (∀ i, ‖e i‖ = 1) →
  ∃ χ : Fin N → LocalCorrespondence.Irr (LocalCorrespondence.lf w) 1, IsUnramifiedCharFamily w e χ

def PrincipalSeriesQuotientParameter : Prop := LocalCorrespondence.LLC → ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ e : Fin N → ℂ, (∀ i, ‖e i‖ = 1) → ∀ χ : Fin N → LocalCorrespondence.Irr (LocalCorrespondence.lf w) 1, IsUnramifiedCharFamily w e χ →
  ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N, LocalCorrespondence.IsQuotientOfInduced χ 0 σ →
    IsUnramifiedWithPowerSums σ (fun m => ∑ i, e i ^ m) ∧
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
      (r (LocalCorrespondence.lf w) N σ).IsTemperedParameter ∧ ArtinGalois.Par.SmallF (r (LocalCorrespondence.lf w) N σ)

def GenericOfSmallParameter₂ : Prop := LocalCorrespondence.LLC → ∀ (x : LocalCorrespondence.LF) (n : ℕ) (τ : LocalCorrespondence.Irr x n), 0 < n →
  (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ArtinGalois.Par.SmallF (r x n τ)) → τ.Generic

def PrincipalSeriesIrreducible : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ e : Fin N → ℂ, (∀ i, ‖e i‖ = 1) → ∀ χ : Fin N → LocalCorrespondence.Irr (LocalCorrespondence.lf w) 1, IsUnramifiedCharFamily w e χ →
    (∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N, LocalCorrespondence.IsQuotientOfInduced χ 0 σ) ∧
    ∀ (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (E : (Σ _ : Fin N, Fin 1) ≃ Fin N)
      (T : ((LocalCorrespondence.lf w).G N → ⨂[ℂ] i, (χ i).V) →ₗ[ℂ] σ.V), Monotone (fun a => (E.symm a).1) →
      T '' LocalCorrespondence.Ind E χ 0 = Set.univ → (∀ f ∈ LocalCorrespondence.Ind E χ 0, ∀ h, T (fun g => f (g * h)) = σ.π h (T f)) →
      Set.InjOn T (LocalCorrespondence.Ind E χ 0)

def PrincipalSeriesSphericalVector : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ e : Fin N → ℂ, (∀ i, ‖e i‖ = 1) → ∀ χ : Fin N → LocalCorrespondence.Irr (LocalCorrespondence.lf w) 1, IsUnramifiedCharFamily w e χ →
  ∀ E : (Σ _ : Fin N, Fin 1) ≃ Fin N, Monotone (fun a => (E.symm a).1) →
  ∃ f₀ ∈ LocalCorrespondence.Ind E χ 0, f₀ ≠ 0 ∧ (∀ h : (LocalCorrespondence.lf w).G N, h ∈ RamanujanSelberg.KO w N → (fun g => f₀ (g * h)) = f₀) ∧
    ∀ (Λ : ((LocalCorrespondence.lf w).G N → ⨂[ℂ] i, (χ i).V) →ₗ[ℂ] ℂ) (g y : (LocalCorrespondence.lf w).G N),
      hkLoc w g (fun x => Λ (fun g' => f₀ (g' * x))) y = sphericalHeckeEigenvalue₂ w e g * Λ (fun g' => f₀ (g' * y))

def URepOf : Prop := UnramifiedCharactersExist → PrincipalSeriesQuotientParameter → GenericOfSmallParameter₂ → PrincipalSeriesIrreducible → PrincipalSeriesSphericalVector → URepSt2
end ArtinGalois.AutomorphicHeckeAnalysis.URep2
