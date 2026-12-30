import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.SpectralMeasureComparison
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.GoodApproximateIdentity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
def Good (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (j L : ℕ) (B : ℝ) (v : RamanujanSelberg.G k r → ℂ) : Prop :=
  Z.InPoincareClosure Sg v ∧ Lev L v ∧ 0 ≤ B ∧ Z.Sob j B v

def ApproximateIdentityGoodVectors : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (L : ℕ), 0 < L → Z.Unr Sg →
  ∃ α κ : ℕ → RamanujanSelberg.G k r → ℂ, (∀ i, IsAdelicTestFunction₂ Sg (α i) ∧ Z.L2 Sg (κ i)) ∧ ∀ (v : RamanujanSelberg.G k r → ℂ) (B : ℝ), Good Z Sg j L B v →
    (∃ B' : ℝ, ∀ᶠ i in atTop, Good Z Sg j L B' (Z.R (α i) v)) ∧
    (∀ᶠ i in atTop, ∀ ν d ν' d', Z.IsMixedSpectralMeasure Sg v (κ i) ν d → Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) v) ν' d' → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G →
      ∫ x, G x * d' x ∂ν' = ∫ x, G x * d x ∂ν) ∧
    ∀ ν d, Z.IsWhittakerSpectralMeasure Sg v ν d → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ ν' d',
      Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) v) ν' d' → ‖∫ x, G x * d' x ∂ν' - ∫ x, G x * d x ∂ν‖ ≤ ε

def XApprG2 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureComparison.XBr → Appr → SMa' → BilinearSpectralMeasure → SpectralMeasureNoShiftsEmbedded → ApproximateIdentityGoodVectors
end ArtinGalois.AutomorphicHeckeAnalysis.GoodApproximateIdentity
