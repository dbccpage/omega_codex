import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadModulusSub : Prop := ∀ (B : Base p) (G G₁ : Subgroup GQ) (S : Set QPlace), G₁ ≤ G →
  B.IsModulus false G S (B.P false) → B.IsModulus false G₁ S (B.P false)

end ArtinAllFieldsProofs.Z.G
