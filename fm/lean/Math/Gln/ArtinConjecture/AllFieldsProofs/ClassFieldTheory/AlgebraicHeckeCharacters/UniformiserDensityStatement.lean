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

def DenseRec : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace), IsFinitePlaceSet K.fixingSubgroup S →
  ∀ rec, IsRec K (levelOf K S) rec → ∀ χ₁ χ₂ : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) →* ℂ_[p]ˣ,
    ArtinAllFieldsProofs.Z.Cont (G := ArtinAllFieldsProofs.Z.Gal K (levelOf K S)) χ₁ → ArtinAllFieldsProofs.Z.Cont (G := ArtinAllFieldsProofs.Z.Gal K (levelOf K S)) χ₂ →
    (∀ w, w ∉ levelOf K S → (p : 𝓞 K) ∉ w.asIdeal → ∀ y, ArtinAllFieldsProofs.Z.IsUnif K w y →
      χ₁ (ArtinAllFieldsProofs.Z.cls K (levelOf K S) y) = χ₂ (ArtinAllFieldsProofs.Z.cls K (levelOf K S) y)) → χ₁ = χ₂

end ArtinAllFieldsProofs.Z.G
