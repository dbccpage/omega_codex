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

def AvatarOfReciprocity : Prop := ∀ (ι : ℂ →+* ℂ_[p]) (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace),
  IsFinitePlaceSet K.fixingSubgroup S → ∀ rec, IsRec K (levelOf K S) rec → ∀ (η : AutomorphicRepresentationsGL.Hecke K) (a : (K →+* ℂ) → ℤ),
    LocalCoefficients.Alg η a → ∀ χ' : GQ → ℂ_[p], IsChar K.fixingSubgroup S χ' →
    (∀ w, w ∉ levelOf K S → (p : 𝓞 K) ∉ w.asIdeal → ∀ y, ArtinAllFieldsProofs.Z.IsUnif K w y →
      pull rec χ' (ArtinAllFieldsProofs.Z.cls K (levelOf K S) y) = ι (η.χ (1, y))) → IsPadicAvatar₂ ι η χ'

end ArtinAllFieldsProofs.Z.G
