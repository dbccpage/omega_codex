import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.WhittakerCoefficientSpectral
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus
def SaRep : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ j : ℕ, ∃ j' : ℕ, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
  (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z), IsCalc Z Sg Φ Rop → ∀ (L : ℕ) (B : ℝ) (u : RamanujanSelberg.G k r → ℂ) (G : Dat k → ℂ)
  (hu : Z.L2 Sg u), 0 < L → Lev L u → Z.Sob j' B u → IsBoundedMeasurable₃ G → (∀ x, ‖G x‖ ≤ 1) →
  (∃ (u' : RamanujanSelberg.G k r → ℂ) (hu' : Z.L2 Sg u'), hu'.2.2.2.toLp u' = Φ G (hu.2.2.2.toLp u)) ∧
  ∀ (u' : RamanujanSelberg.G k r → ℂ) (hu' : Z.L2 Sg u'), hu'.2.2.2.toLp u' = Φ G (hu.2.2.2.toLp u) → Lev L u' ∧ Z.Sob j B u'
def WhittakerCoefficientAdditive : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (u u' : RamanujanSelberg.G k r → ℂ), Continuous u → Continuous u' →
  (∀ (a : RationalGeneralLinear k r) g, u (a.1 * g) = u g) → (∀ (a : RationalGeneralLinear k r) g, u' (a.1 * g) = u' g) → Z.WhittakerCoefficientAt (u - u') 1 = Z.WhittakerCoefficientAt u 1 - Z.WhittakerCoefficientAt u' 1
def SaUniq : Prop := SatakeG → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) ν d ν' d',
  Z.Unr Sg → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg w ν' d' → ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) →
    ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν'
end ArtinGalois.AutomorphicHeckeAnalysis.WhittakerCoefficientSpectral
