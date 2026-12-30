import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def TrivialHeckeGamma : Prop := ∀ (α : Form), α.IsHecke (AutomorphicRepresentationsGL.Hecke.one α.K) (fun _ => 0) → ∀ w : RamanujanSelberg.Pl α.K,
  ArtinSoluble.X.Katz.selfDual (K := α.K) {w} = 1 →
    ∀ᶠ s in atTop.comap Complex.re, α.gamma w s =
      (1 - ((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) / (1 - ((LocalCorrespondence.lf w).q : ℂ) ^ (s - 1))

end ArtinAllFieldsProofs.Z.G
