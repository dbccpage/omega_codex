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

def GammaTate : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec),
  LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (c : (w.adicCompletion K)ˣ →* ℂˣ), Continuous c → ∀ (n : ℕ), n = 1 →
  ∀ (V V' : LocalCorrespondence.WD (LocalCorrespondence.lf w) n) (Φ : (LocalCorrespondence.lf w).W) (ψ : AddChar (LocalCorrespondence.lf w).K Circle),
    (∀ u, (V.ρ u).det = (c (a (LocalCorrespondence.lf w) u) : ℂ)) → V.IsDual V' → LocalCorrespondence.LF.deg Φ = -1 → IsStdPsi w ψ →
    ∀ᶠ s in ArtinAllFieldsProofs.Z.far, ArtinAllFieldsProofs.Z.gamma w (ArtinAllFieldsProofs.Z.X.quasiCharacterFun c) s = V.eps ε Φ ψ s * V.WeilDeligneLFactorInv Φ s / V'.WeilDeligneLFactorInv Φ (1 - s)

end ArtinAllFieldsProofs.Z.G
