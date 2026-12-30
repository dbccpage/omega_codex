import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadFrobUnif : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace), IsFinitePlaceSet K.fixingSubgroup S →
  ∀ rec, IsRec K (levelOf K S) rec → ∀ v, v ∉ S → ∀ φ, IsFrob K.fixingSubgroup v φ →
  ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, v.ideal.under (𝓞 K) = w.asIdeal → ∀ y, ArtinAllFieldsProofs.Z.IsUnif K w y →
  ∀ f : GQ → ℂ_[p], IsFn K.fixingSubgroup S f → ∀ g,
    pull rec f (ArtinAllFieldsProofs.Z.cls K _ y * g) = pull rec (fun x => f (φ * x)) g

end ArtinAllFieldsProofs.Z.G
