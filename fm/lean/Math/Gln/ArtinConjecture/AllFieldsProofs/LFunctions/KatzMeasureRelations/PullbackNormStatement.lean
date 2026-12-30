import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadPullNorm : Prop := ∀ (K K₁ : IntermediateField ℚ Qb) [NumberField K] [NumberField K₁] (h : K ≤ K₁),
  letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  ∀ S : Set QPlace, IsFinitePlaceSet K.fixingSubgroup S → ∀ rec rec₁, IsRec K (levelOf K S) rec →
    IsRec K₁ (ArtinAllFieldsProofs.Z.above K K₁ (levelOf K S)) rec₁ →
    ∀ N : ArtinAllFieldsProofs.Z.Gal K₁ (ArtinAllFieldsProofs.Z.above K K₁ (levelOf K S)) →ₜ* ArtinAllFieldsProofs.Z.Gal K (levelOf K S),
    (∀ g (x : GQ) (hx₁ : x ∈ K₁.fixingSubgroup) (hx : x ∈ K.fixingSubgroup),
        rec₁ g = QuotientGroup.mk ⟨x, hx₁⟩ → rec (N g) = QuotientGroup.mk ⟨x, hx⟩) →
    ∀ f : GQ → ℂ_[p], IsFn K.fixingSubgroup S f → ∀ g, pull rec f (N g) = pull rec₁ f g

end ArtinAllFieldsProofs.Z.G
