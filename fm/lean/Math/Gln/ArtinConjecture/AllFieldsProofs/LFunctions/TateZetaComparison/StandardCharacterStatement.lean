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

def PsiStd : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K),
  (∃ ψ : AddChar (LocalCorrespondence.lf w).K Circle, IsStdPsi w ψ) ∧
    ∀ ψ : AddChar (LocalCorrespondence.lf w).K Circle, IsStdPsi w ψ → ∀ x, ((ψ x : Circle) : ℂ) = ArtinAllFieldsProofs.Z.localAdditiveCharacter w x

end ArtinAllFieldsProofs.Z.G
