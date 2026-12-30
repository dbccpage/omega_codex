import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.UnramifiedCochainConstruction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem exists_unram (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : ∃ y : 𝔾 p → Mat n R, Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c y v e ∧
    (∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (y g) (x g)) ∧
    Unr D Z ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) y := by
  obtain ⟨U, hU⟩ := H.exists_U
  exact ⟨H.y U, H.of_cong (H.y_cont hU) (H.y_cong U), fun g _ => H.y_cong U g, H.y_unr U⟩

end ArtinAllFieldsProofs.OrderLiftingStep
