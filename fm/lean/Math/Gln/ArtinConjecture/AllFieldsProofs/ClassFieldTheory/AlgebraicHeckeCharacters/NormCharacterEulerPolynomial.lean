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

def NormCharacterForm : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (ι : ℂ →+* ℂ_[p]),
  (∃ α : Form, α.K = K ∧ ∃ h : α.K = K, α.IsHecke (h ▸ AutomorphicRepresentationsGL.Hecke.abs K 1) (fun _ => 1)) ∧
  ∀ (α : Form) (h : α.K = K), α.IsHecke (h ▸ AutomorphicRepresentationsGL.Hecke.abs K 1) (fun _ => 1) → (∀ g, α.wt g = {1}) ∧
    ∀ᶠ v in almostAll, ∀ φ, IsFrob α.G v φ →
      α.H ι v = 1 - C (ι (((LocalCorrespondence.lf (α.pl v)).q : ℂ))⁻¹) * X

end ArtinAllFieldsProofs.Z.G
