import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadProjGal : Prop := GlobalClassFieldTheory → ∀ (K : IntermediateField ℚ Qb) [NumberField K], IsTotallyComplex K →
  ∀ (S S' : Set QPlace), IsFinitePlaceSet K.fixingSubgroup S → IsFinitePlaceSet K.fixingSubgroup S' → S ⊆ S' →
  ∀ rec rec', IsRec K (levelOf K S) rec → IsRec K (levelOf K S') rec' →
  ∀ φ : ArtinAllFieldsProofs.Z.Gal K (levelOf K S') →ₜ* ArtinAllFieldsProofs.Z.Gal K (levelOf K S), (∀ y, φ (ArtinAllFieldsProofs.Z.cls K _ y) = ArtinAllFieldsProofs.Z.cls K _ y) →
  ∀ f : GQ → ℂ_[p], IsFn K.fixingSubgroup S f → ∀ g, pull rec f (φ g) = pull rec' f g

end ArtinAllFieldsProofs.Z.G
