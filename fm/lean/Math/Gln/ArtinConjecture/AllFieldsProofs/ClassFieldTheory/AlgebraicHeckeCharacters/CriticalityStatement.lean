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

def CritIff : Prop := ∀ (B : Base p) [NumberField (fieldE B)] (π' : Form) (k : (π'.K →+* ℂ) → ℤ)
  (h : fieldE B ≤ π'.K), (∀ σ, π'.weights σ = {k σ}) →
    letI := algOf B h
    (π'.Critical (B.type false) ↔ ∀ σ, (σ ∈ ArtinAllFieldsProofs.Z.Φ (fieldE B) (embE B) π'.K → 1 ≤ k σ) ∧
      (σ ∉ ArtinAllFieldsProofs.Z.Φ (fieldE B) (embE B) π'.K → k σ ≤ 0))

end ArtinAllFieldsProofs.Z.G
