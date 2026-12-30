import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.MeasurableDensities
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)

section defs
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def leftCosetIndicator {G : Type} [Group G] (U : Subgroup G) (y : G) : G → ℂ := fun z => if y⁻¹ * z ∈ U then 1 else 0

def SobolevTestHypotheses [IsTotallyComplex k] (Z : Fix k r) (j : ℕ) (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) : Prop :=
  T ⊆ Sg ∧ Z.Unr Sg ∧ Measurable h₀ ∧ (∀ w ∈ T, ∀ y g, h₀ (g * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ g) ∧
  (∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → ∃ L B, 0 < L ∧ 0 ≤ B ∧ Z.InPoincareClosure Sg (Z.P fun g => h₀ g * h (prT T g)) ∧
    Lev L (Z.P fun g => h₀ g * h (prT T g)) ∧ Z.Sob j B (Z.P fun g => h₀ g * h (prT T g)) ∧
    ∀ g, IntegrableOn (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) Z.DU Z.μU ∧
      ∀ u : AdelicUpperUnipotent k r, Summable fun a : RationalGeneralLinear k r => ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) ∧
  (∀ u : AdelicUpperUnipotent k r, (∀ w ∉ T, cpt w u.1 = 1) → (∀ i j, (u.1.val i j).1 = if i = j then 1 else 0) → ∀ g, h₀ (u.1 * g) = h₀ g)

def IsSpectralMeasureDensity [IsTotallyComplex k] (Z : Fix k r) (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) (ν₀ : Measure (Dat k))
    (K : Dat k → (GT T r → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → ∀ ν d, Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d →
    Integrable (fun x => K x h) ν₀ ∧ ∀ F, IsBoundedMeasurable₃ F → ∫ x, F x * d x ∂ν = ∫ x, F x * K x h ∂ν₀

def HasLocalWhittakerProperties (T : Finset (RamanujanSelberg.Pl k)) (w : T) (ψ : AddChar (lf w.1).K Circle) (σ' : LocalCorrespondence.Irr (lf w.1) r)
    (K : (GT T r → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  (∀ n : (lf w.1).G r, n.val.BlockTriangular id → (∀ i, n.val i i = 1) → ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h →
    K (fun z => h (Pi.mulSingle w n⁻¹ * z)) = ((ψ (∑ i, ∑ j, if i.val + 1 = j.val then n.val i j else 0) : ℂ))⁻¹ * K h) ∧
  ∀ (V : Subgroup ((lf w.1).G r)) (h : GT T r → ℂ) (s : Finset ((lf w.1).G r)) (c : (lf w.1).G r → ℂ),
    IsOpen (V : Set ((lf w.1).G r)) → IsCompact (V : Set ((lf w.1).G r)) → IsLocallyConstant h → HasCompactSupport h →
    (∀ z, ∀ u ∈ V, h (z * Pi.mulSingle w u) = h z) →
    (∀ y : σ'.V, (∀ u ∈ V, σ'.π u y = y) → ∑ g ∈ s, c g • σ'.π g y = 0) →
    K (fun z => ∑ g ∈ s, c g * h (z * Pi.mulSingle w g)) = 0
end defs

def ExistsSpectralDensities : Prop := SMa' → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ),
  SobolevTestHypotheses Z j Sg T h₀ → ∃ (ν₀ : Measure (Dat k)) (K : Dat k → (GT T r → ℂ) →ₗ[ℂ] ℂ), IsFiniteMeasure ν₀ ∧
    (∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → Measurable fun x => K x h) ∧
    (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x) ∧ IsSpectralMeasureDensity Z Sg T h₀ ν₀ K

def SpectralDensityRelations : Prop := Tree → SMa' → SMb' → TrMeas → AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ,
  ∀ (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) (ν₀ : Measure (Dat k)) (K : Dat k → (GT T r → ℂ) →ₗ[ℂ] ℂ),
    SobolevTestHypotheses Z j Sg T h₀ → IsFiniteMeasure ν₀ →
    (∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → Measurable fun x => K x h) →
    (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x) → IsSpectralMeasureDensity Z Sg T h₀ ν₀ K →
    ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x ∧ ∀ (w : T) (σ : LocalCorrespondence.Irr (lf w.1) r), IsobaricHasFiniteParameter rec w.1 S (rec _ r σ) →
      ∃ σ' : LocalCorrespondence.Irr (lf w.1) r, σ.IsDual σ' ∧ HasLocalWhittakerProperties T w (Z.ψl w.1) σ' (K x)

def LocalWhittakerOnCosets : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (T : Finset (RamanujanSelberg.Pl k)) (w : T)
  (ψ : AddChar (lf w.1).K Circle) (σ σ' : LocalCorrespondence.Irr (lf w.1) r) (K : (GT T r → ℂ) →ₗ[ℂ] ℂ) (U : Subgroup (GT T r)),
  0 < r → Continuous ψ → ψ ≠ 1 → σ.Generic → σ.IsDual σ' → HasLocalWhittakerProperties T w ψ σ' K →
  IsOpen (U : Set (GT T r)) → IsCompact (U : Set (GT T r)) →
  ∀ y : GT T r, (fun a => K (leftCosetIndicator U (Function.update y w a))) ∈ σ.Wh ψ⁻¹

def InvariantSumOfCosetIndicators : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (T : Finset (RamanujanSelberg.Pl k)) (U : Subgroup (GT T r))
  (μ : Measure (GT T r)), μ.IsHaarMeasure → IsOpen (U : Set (GT T r)) → IsCompact (U : Set (GT T r)) →
  ∀ (L : (GT T r → ℂ) →ₗ[ℂ] ℂ) (h : GT T r → ℂ), HasCompactSupport h → (∀ y, ∀ u ∈ U, h (y * u) = h y) →
    ∫ y, h y * (L (leftCosetIndicator U y) / (μ U).toReal) ∂μ = L h

def LocalAddCharContinuousNontrivial : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : Fix k r) (w : RamanujanSelberg.Pl k),
  Continuous (Z.ψl w) ∧ Z.ψl w ≠ 1

def ExistsSpectralDensitiesClaim : Prop := ExistsSpectralDensities
def SpectralDensityRelationsClaim : Prop := SpectralDensityRelations
def LocalWhittakerOnCosetsClaim : Prop := LocalWhittakerOnCosets
def J : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ExistsSpectralDensities → SpectralDensityRelations → LocalWhittakerOnCosets → ArtinGalois.AdelicMeasuresSpectralDensities.MeasurableDensityOfSpectralMeasure
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities
