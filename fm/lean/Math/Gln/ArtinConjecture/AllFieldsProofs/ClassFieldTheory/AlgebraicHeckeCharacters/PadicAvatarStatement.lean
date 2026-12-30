import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def HeckePadic : Prop := ∀ (ι : ℂ →+* ℂ_[p]) (K : Type) [Field K] [NumberField K], IsTotallyComplex K →
  ∀ (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)), (∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ S) →
  ∀ (η : AutomorphicRepresentationsGL.Hecke K) (k : (K →+* ℂ) → ℤ), LocalCoefficients.Alg η (-k) → (∀ w, w ∉ S → η.Unr w) →
    (∃ n : ℕ, ∀ y, ArtinAllFieldsProofs.Z.Near (p := p) n y → η.χ (1, y) = 1) ∧
    ∃ χη : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ, ArtinAllFieldsProofs.Z.Cont (G := ArtinAllFieldsProofs.Z.Gal K S) χη ∧
      ∀ y, (χη (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) = ι (η.χ (1, y)) * ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ y.val ^ k σ

end ArtinAllFieldsProofs.Z.G
