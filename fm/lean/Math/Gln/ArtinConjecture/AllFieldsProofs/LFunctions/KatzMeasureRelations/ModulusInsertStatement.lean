import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadModulusInsert : Prop := ∀ (B : Base p) (G : Subgroup GQ) (S : Set QPlace) (v : QPlace),
  B.IsModulus false G S (B.P false) → v ∉ S → B.IsModulus false G (S ∪ primeOf G v) (B.P false)

end ArtinAllFieldsProofs.Z.G
