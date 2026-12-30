import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def NormCharacterAdelic : Prop := ∀ (K : Type) [Field K] [NumberField K], IsTotallyComplex K → ∀ (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)),
  S.Finite → (∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ S) → ∀ ι : ℂ →+* ℂ_[p],
    ∃ χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ, ArtinAllFieldsProofs.Z.Cont (G := ArtinAllFieldsProofs.Z.Gal K S) χ ∧ ArtinAllFieldsProofs.Z.IsAlg ι χ (fun _ => 1) ∧
      ∀ w, w ∉ S → ArtinAllFieldsProofs.Z.frob S χ w = ((ArtinAllFieldsProofs.Z.nrm K w : ℂ_[p]))⁻¹

end ArtinAllFieldsProofs.Z.G
