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

def TateHat : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)), IsStdPsi w D.ψ →
  ∀ φ : (Fin 1 → (LocalCorrespondence.lf w).K) → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
    ∀ b, LocalCorrespondence.hat D φ b = ArtinAllFieldsProofs.Z.fourier w (fun x => φ (fun _ => x)) (b 0)

end ArtinAllFieldsProofs.Z.G
