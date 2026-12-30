import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.MovingPlaceInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.TwistedAction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.x_M₂ [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hg : g ∈ M₂)
    (hΓ : g ∈ D.Γ) : ∃ f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule, x g = 1 + f :=
  H.exists_solution_eq_one_add_of_mem hg hΓ

end ArtinAllFieldsProofs.OrderLiftingStep
