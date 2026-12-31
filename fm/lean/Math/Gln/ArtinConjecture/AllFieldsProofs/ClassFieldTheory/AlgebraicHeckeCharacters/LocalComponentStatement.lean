import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def SmoothPartLocalEq : Prop := ∀ (ι : ℂ →+* ℂ_[p]) (K : Type) [Field K] [NumberField K] (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K))
  (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (η : AutomorphicRepresentationsGL.Hecke K),
    (∀ y, ArtinAllFieldsProofs.Z.sm ι χ k y = ι (η.χ (1, y))) →
    ∀ (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : w.adicCompletion K) (hx : x ≠ 0),
      ArtinAllFieldsProofs.Z.smoothCharacterAt ι S χ k w x = (η.loc w (Units.mk0 x hx) : ℂ)

end ArtinAllFieldsProofs.Z.G
