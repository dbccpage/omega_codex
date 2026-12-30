import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def WtUnique : Prop := ∀ (ι : ℂ →+* ℂ_[p]) (K : Type) [Field K] [NumberField K] (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K))
  (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k k' : (K →+* ℂ) → ℤ), ArtinAllFieldsProofs.Z.IsAlg ι χ k → ArtinAllFieldsProofs.Z.IsAlg ι χ k' → k = k'

end ArtinAllFieldsProofs.Z.G
