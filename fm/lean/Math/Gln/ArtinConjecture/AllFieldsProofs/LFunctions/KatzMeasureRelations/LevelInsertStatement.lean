import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadLevelInsert : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace),
  IsFinitePlaceSet K.fixingSubgroup S → ∀ v, v ∉ S → ∃ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, v.ideal.under (𝓞 K) = w.asIdeal ∧ w ∉ levelOf K S ∧
    levelOf K (S ∪ primeOf K.fixingSubgroup v) = insert w (levelOf K S)

end ArtinAllFieldsProofs.Z.G
