import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadArtinChars : Prop := ∀ (K K₁ : IntermediateField ℚ Qb) [NumberField K] [NumberField K₁] (h : K ≤ K₁),
  letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  ∀ S : Set QPlace, IsFinitePlaceSet K.fixingSubgroup S → ∀ rec rec₁, IsRec K (levelOf K S) rec →
    IsRec K₁ (ArtinAllFieldsProofs.Z.above K K₁ (levelOf K S)) rec₁ →
    ∀ N : ArtinAllFieldsProofs.Z.Gal K₁ (ArtinAllFieldsProofs.Z.above K K₁ (levelOf K S)) →ₜ* ArtinAllFieldsProofs.Z.Gal K (levelOf K S),
    (∀ g (x : GQ) (hx₁ : x ∈ K₁.fixingSubgroup) (hx : x ∈ K.fixingSubgroup),
        rec₁ g = QuotientGroup.mk ⟨x, hx₁⟩ → rec (N g) = QuotientGroup.mk ⟨x, hx⟩) →
    ∀ (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]), Fintype.card I = K₁.fixingSubgroup.relIndex K.fixingSubgroup →
      (∀ i, IsChar K.fixingSubgroup S (α i) ∧ ∀ g ∈ K₁.fixingSubgroup, α i g = 1) →
      (∀ i j, i ≠ j → ∃ g ∈ K.fixingSubgroup, α i g ≠ α j g) →
        IsAbelianGalois K K₁ ∧ ArtinAllFieldsProofs.Z.Unram K K₁ (levelOf K S) ∧
        ∃ e : I ≃ {α' : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) →* ℂ_[p]ˣ // ∀ g, α' (N g) = 1},
          ∀ i g, ((e i).1 g : ℂ_[p]) = pull rec (α i) g

end ArtinAllFieldsProofs.Z.G
