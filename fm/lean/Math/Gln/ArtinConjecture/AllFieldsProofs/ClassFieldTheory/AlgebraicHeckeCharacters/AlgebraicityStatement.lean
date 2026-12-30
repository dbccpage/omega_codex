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

def AlgOfEq : Prop := ∀ (ι : ℂ →+* ℂ_[p]) (K : Type) [Field K] [NumberField K] (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K))
  (η : AutomorphicRepresentationsGL.Hecke K) (k : (K →+* ℂ) → ℤ) (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ),
    (∃ n : ℕ, ∀ y, ArtinAllFieldsProofs.Z.Near (p := p) n y → η.χ (1, y) = 1) →
    (∀ y, (χ (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) = ι (η.χ (1, y)) * ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ y.val ^ k σ) →
    ArtinAllFieldsProofs.Z.IsAlg ι χ k ∧ ∀ y, ArtinAllFieldsProofs.Z.sm ι χ k y = ι (η.χ (1, y))

end ArtinAllFieldsProofs.Z.G
