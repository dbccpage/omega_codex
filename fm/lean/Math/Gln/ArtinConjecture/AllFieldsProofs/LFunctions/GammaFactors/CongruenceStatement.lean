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

def GammaCongr : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (c c' : w.adicCompletion K → ℂ),
  (∀ x, x ≠ 0 → c x = c' x) → ∀ s, ArtinAllFieldsProofs.Z.gamma w c s = ArtinAllFieldsProofs.Z.gamma w c' s

end ArtinAllFieldsProofs.Z.G
