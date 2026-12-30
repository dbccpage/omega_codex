import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadLevelAbove : Prop := ∀ (K K₁ : IntermediateField ℚ Qb) [NumberField K] [NumberField K₁] (h : K ≤ K₁),
  letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  ∀ S : Set QPlace, IsFinitePlaceSet K.fixingSubgroup S → levelOf K₁ S = ArtinAllFieldsProofs.Z.above K K₁ (levelOf K S)

end ArtinAllFieldsProofs.Z.G
