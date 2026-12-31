import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def HeckeOfSmoothPart : Prop := ∀ (ι : ℂ →+* ℂ_[p]) (K : Type) [Field K] [NumberField K], IsTotallyComplex K →
  ∀ (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ),
    (∃ U : Subgroup (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ, IsOpen (U : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) ∧ ∀ y ∈ U, ArtinAllFieldsProofs.Z.sm ι χ k y = 1) →
    ∃ η : AutomorphicRepresentationsGL.Hecke K, LocalCoefficients.Alg η (-k) ∧ ∀ y, ι (η.χ (1, y)) = ArtinAllFieldsProofs.Z.sm ι χ k y

end ArtinAllFieldsProofs.Z.G
