import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadPullCont : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace) rec,
  IsRec K (levelOf K S) rec → ∀ f : GQ → ℂ_[p], IsFn K.fixingSubgroup S f → Continuous (pull rec f)

end ArtinAllFieldsProofs.Z.G
