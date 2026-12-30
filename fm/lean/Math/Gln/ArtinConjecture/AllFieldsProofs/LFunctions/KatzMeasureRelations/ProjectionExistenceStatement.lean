import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadProjExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K),
  ∃ φ : ArtinAllFieldsProofs.Z.Gal K (insert w S) →ₜ* ArtinAllFieldsProofs.Z.Gal K S, ∀ y, φ (ArtinAllFieldsProofs.Z.cls K _ y) = ArtinAllFieldsProofs.Z.cls K S y

end ArtinAllFieldsProofs.Z.G
