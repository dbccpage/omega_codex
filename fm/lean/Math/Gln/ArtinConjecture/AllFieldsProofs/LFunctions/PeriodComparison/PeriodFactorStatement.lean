import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def PerEq : Prop := ∀ (B : Base p) [NumberField (fieldE B)] (π' : Form) (k : (π'.K →+* ℂ) → ℤ)
  (h : fieldE B ≤ π'.K), (∀ σ, π'.weights σ = {k σ}) →
    letI := algOf B h
    π'.Per B.ι (B.type false) (fun _ => ArtinAllFieldsProofs.Z.Ω B.ι (fieldE B) (embE B)) =
      ArtinAllFieldsProofs.Z.Per B.ι (fieldE B) (embE B) (K := π'.K) k

end ArtinAllFieldsProofs.Z.G
