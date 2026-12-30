import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ScalarExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.act_triv [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e)
    (X Y : 𝔾 p → Mat n R) (hA : ∀ g ∈ D.L, ∀ a ∈ 𝒜, X g * a * (Y g)⁻¹ ∈ 𝒜)
    (hmul : ∀ g ∈ D.L, ∀ h ∈ D.L, ∀ a ∈ 𝒜,
      X (g * h) * a * (Y (g * h))⁻¹ - X g * (X h * a * (Y h)⁻¹) * (Y g)⁻¹ ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule)
    (hlc : ∃ U : OpenSubgroup (𝔾 p), ∀ g ∈ D.L, ∀ u ∈ U, u ∈ D.L → ∀ a ∈ 𝒜,
      X (g * u) * a * (Y (g * u))⁻¹ - X g * a * (Y g)⁻¹ ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule)
    (hpow : ∀ g ∈ D.L, ∃ t : ℕ, ∀ a ∈ 𝒜,
      X (g ^ p ^ t) * a * (Y (g ^ p ^ t))⁻¹ - a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule)
    (hunr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.L → ∀ a ∈ 𝒜,
      X g * a * (Y g)⁻¹ - a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule) :
    ∀ g ∈ M₁, ∀ a ∈ 𝒜, X g * a * (Y g)⁻¹ - a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
  obtain ⟨s, hs, hspan⟩ := H.hgen
  obtain ⟨U, hU⟩ := hlc
  have hL := reps_V H.hQ H.p_mem hs hspan
    (fun g => twV 𝒜 (IsLocalRing.maximalIdeal R) (X g) (Y g)⁻¹)
    (fun g hg h hh => twistQuotient_eq_comp_of_sub_mem (hA _ (mul_mem hg hh)) (hA g hg) (hA h hh) (hmul g hg h hh))
    ⟨U, fun g₀ hg₀ g hg hgu => by
      have h1 := hU g₀ hg₀ _ hgu (mul_mem (inv_mem hg₀) hg)
      rw [mul_inv_cancel_left] at h1
      exact twistQuotient_eq_of_sub_mem (hA g hg) (hA g₀ hg₀) h1⟩
    (fun g hg => let ⟨t, ht⟩ := hpow g hg; ⟨t, (twistQuotient_eq_id_iff (hA _ (pow_mem hg _))).2 ht⟩)
    (fun w hw g hg hgL => (twistQuotient_eq_id_iff (hA g hgL)).2 (hunr w hw g hg hgL))
  intro g hg
  exact (twistQuotient_eq_id_iff (hA g (H.hQ.le₁ hg))).1 (hL g hg)

end ArtinAllFieldsProofs.OrderLiftingStep
