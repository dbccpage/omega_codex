import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ChartConjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.chart_all [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {ι₀ : Type} {w₀ : ι₀ → Place p}
    {τ φ : ι₀ → D.k.toSubgroup} (hR : DeepRepresentatives D Z v w₀ τ φ) (x₁ : 𝔾 p → Mat n R)
    (hcont : IsCont R fun g : D.k.toSubgroup => x₁ g) (hres : ∀ g ∈ D.k, IsResiduallyTrivial (x₁ g))
    (hmul : ∀ g ∈ D.k, ∀ h ∈ D.k,
      Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x₁ (g * h)) (x₁ g * x₁ h))
    (hΓ : ∀ g ∈ D.Γ, x₁ g ∈ 𝒜) (hnrm : ∀ g ∈ D.k, Nrm 𝒜 (x₁ g))
    (hch : ∀ i, ∃ E ∈ 𝔠 (w₀ i) • (Algebra.adjoin R {x₁ (φ i)}).toSubmodule,
      Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x₁ (τ i)) (1 + E)) :
    ∀ q : Marked p, q.w ∈ Z → q.IsOver D.k →
      ∃ E ∈ 𝔠 q.w • (Algebra.adjoin R {x₁ q.φ}).toSubmodule,
        Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x₁ q.τ) (1 + E) :=
  H.chart_all_of_finite hR x₁ hcont hres hmul hΓ hnrm hch

end ArtinAllFieldsProofs.OrderLiftingStep
