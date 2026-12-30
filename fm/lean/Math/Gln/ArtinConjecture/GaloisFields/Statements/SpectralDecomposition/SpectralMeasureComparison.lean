import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
def XBr : Prop := SpectralMeasureNoShiftsEmbedded → BilinearSpectralMeasure → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (u α κ : RamanujanSelberg.G k r → ℂ)
  (ν : Measure (Dat k)) (d : Dat k → ℂ) (ν' : Measure (Dat k)) (d' : Dat k → ℂ),
  Z.Unr Sg → Z.InPoincareClosure Sg u → IsAdelicTestFunction₂ Sg α → Z.L2 Sg κ →
  (∀ w, Z.L2 Sg w → Z.WhittakerCoefficientAt (Z.R α w) 1 = ∫ g in Z.D, w g * star (κ g) ∂Z.μ) →
  Z.IsMixedSpectralMeasure Sg u κ ν d → Z.IsWhittakerSpectralMeasure Sg (Z.R α u) ν' d' → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → ∫ x, G x * d x ∂ν = ∫ x, G x * d' x ∂ν'

def XKeyF2 : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ j0 : ℕ, ∃ j : ℕ, ∀ Sg : Finset (RamanujanSelberg.Pl k), Z.Unr Sg →
  (∀ (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (β : RamanujanSelberg.G k r → ℂ), Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob j B w →
    IsAdelicTestFunction₂ Sg β → ∃ (L' : ℕ) (B' : ℝ), 0 < L' ∧ 0 ≤ B' ∧ Z.InPoincareClosure Sg (Z.R β w) ∧ Lev L' (Z.R β w) ∧
      Z.Sob j0 B' (Z.R β w)) ∧
  ∀ f f' : RamanujanSelberg.G k r → ℂ, Z.InPoincareClosure Sg f → Z.InPoincareClosure Sg f' → Z.InPoincareClosure Sg (fun g => f g - f' g)

def ApproximateDeltaOnFunctions : Prop := Appr → ApproximateIdentityL2 → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ j0 : ℕ, ∃ j : ℕ, ∀ (Sg : Finset (RamanujanSelberg.Pl k))
  (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (v : RamanujanSelberg.Pl k) (U : Subgroup ((lf v).G r)),
  Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob j B w → v ∈ Sg → (∀ x ∈ U, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) →
  IsOpen (U : Set ((lf v).G r)) → IsCompact (U : Set ((lf v).G r)) →
  ∃ γ : ℕ → RamanujanSelberg.G k r → ℂ, (∀ b, IsAdelicTestFunction₂ Sg (γ b) ∧ ∀ u ∈ U, ∀ g, γ b (RamanujanSelberg.finitePlaceEmbedding v u * g) = γ b g) ∧
    ∀ (s : Finset ((lf v).G r)) (c : (lf v).G r → ℂ), ∃ L' : ℕ, 0 < L' ∧
      (∀ b, Z.InPoincareClosure Sg (fun g => ∑ x ∈ s, c x * Z.R (γ b) w (g * RamanujanSelberg.finitePlaceEmbedding v x)) ∧
        Lev L' (fun g => ∑ x ∈ s, c x * Z.R (γ b) w (g * RamanujanSelberg.finitePlaceEmbedding v x)) ∧
        ∃ B', 0 ≤ B' ∧ Z.Sob j0 B' (fun g => ∑ x ∈ s, c x * Z.R (γ b) w (g * RamanujanSelberg.finitePlaceEmbedding v x))) ∧
      ∃ e : ℕ → ℝ, (∀ b, 0 ≤ e b) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ b,
        Z.InPoincareClosure Sg (fun g => ∑ x ∈ s, c x * Z.R (γ b) w (g * RamanujanSelberg.finitePlaceEmbedding v x) - ∑ x ∈ s, c x * w (g * RamanujanSelberg.finitePlaceEmbedding v x)) ∧
        Lev L' (fun g => ∑ x ∈ s, c x * Z.R (γ b) w (g * RamanujanSelberg.finitePlaceEmbedding v x) - ∑ x ∈ s, c x * w (g * RamanujanSelberg.finitePlaceEmbedding v x)) ∧
        Z.Sob j0 (e b) (fun g => ∑ x ∈ s, c x * Z.R (γ b) w (g * RamanujanSelberg.finitePlaceEmbedding v x) - ∑ x ∈ s, c x * w (g * RamanujanSelberg.finitePlaceEmbedding v x))
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureComparison
