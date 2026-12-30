import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.SmoothRepresentatives
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus
def SatUnit : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : RamanujanSelberg.Form k) (v : RamanujanSelberg.Pl k) (ψ : RamanujanSelberg.G k f.n → ℂ)
  (b : Multiset ℂ), ψ ∈ SatakeSpan f.φ → ψ ≠ 0 → RamanujanSelberg.Sat v ψ b → b.map star = b.map (·⁻¹)
def SaUniq2 : Prop := SatakeG → SatUnit → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) ν d ν' d',
  Z.Unr Sg → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg w ν' d' → ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) →
    ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν'
end ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness
