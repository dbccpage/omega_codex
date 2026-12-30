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

def TateZeta : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)),
  ∃ d : ℂ, d ≠ 0 ∧ ∀ (W W' : (LocalCorrespondence.lf w).G 1 → ℂ) (C : ℂ) (c : (w.adicCompletion K)ˣ →* ℂˣ), Continuous c →
    (∀ g, W g * W' g = C * (c (Matrix.GeneralLinearGroup.det g) : ℂ)) →
    ∀ φ : (Fin 1 → (LocalCorrespondence.lf w).K) → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
      ∀ᶠ s in ArtinAllFieldsProofs.Z.far, LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ s = C * d * ArtinAllFieldsProofs.Z.zeta w (fun x => φ (fun _ => x)) (ArtinAllFieldsProofs.Z.X.quasiCharacterFun c) s

end ArtinAllFieldsProofs.Z.G
