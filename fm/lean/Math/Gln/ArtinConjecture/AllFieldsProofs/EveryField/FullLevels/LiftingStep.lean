import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Charts
import Gln.ArtinConjecture.AllFields.Selmer.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Lift
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EventuallyFullOrder
open ArtinSoluble ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}

theorem exists_step {M₁ M₂ : Subgroup (𝔾 p)} (hQ : IsTrivialisingSubgroupPair D n M₁ M₂) {Z : Set (Place p)} (hZ : ArtinSoluble.IsLevel D.K.G Z) (hZF : IsStable D.F Z)
    (hZA : ∀ w ∈ Z, w ∈ pPlaces p ∨ (w.IsMoving ∧ w.D ≤ D.Γ))
    {R : Type} [CommRing R] [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R))
    (𝒜 : Subalgebra R (Mat n R)) (𝔟 : Ideal R) (𝔠 : Place p → Ideal R) (c x : 𝔾 p → Mat n R)
    {σ : Type} [Finite σ] {v : σ → Place p} (hv : IsReps D.F (pPlaces p) v) (e : σ → Mat n R)
    (h𝔠 : ∀ w, 𝔟 ≤ 𝔠 w ∧ 𝔠 w ≠ ⊤ ∧ ∀ g ∈ D.F, 𝔠 (g • w) = 𝔠 w)
    (hgen : ∃ s : Finset (Mat n R), s.card ≤ 2 * (n + 1) ^ 2 ∧ Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule)
    (htr : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜) (hnorm : ∀ g ∈ D.k, ∀ a ∈ 𝒜, c g * a * c g⁻¹ ∈ 𝒜) (hc : IsPar D Z 𝔠 ⊥ c)
    (he : ∀ i, e i ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule) (hF : Fills D M₂ Z)
    (hx : IsOrdSol D Z 𝒜 (IsLocalRing.maximalIdeal R) 𝔠 (𝔟 • 𝒜.toSubmodule) (𝔟 • 𝒜.toSubmodule) c x v e) :
    ∃ (x₁ : 𝔾 p → Mat n R) (e₁ f₁ : σ → Mat n R),
      IsOrdSol2 D Z 𝒜 (IsLocalRing.maximalIdeal R) 𝔠 ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule)
        (𝔟 • 𝒜.toSubmodule) c x₁ v e₁ f₁ ∧
      (∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (x₁ g) (x g)) ∧ (∀ i, e₁ i - e i ∈ 𝔟 • 𝒜.toSubmodule) ∧
      ∀ i, (1 + f₁ i).transpose * (1 + e₁ i) - 1 ∈ 𝔟 • 𝒜.toSubmodule ∧ f₁ i ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
  have H : ArtinAllFieldsProofs.OrderLiftingStep.Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e :=
    ⟨hQ, hZ, hZF, hZA, hp, hv, h𝔠, hgen, htr, hnorm, hc, he, hF, hx⟩
  obtain ⟨y, Hy, hyx, hU⟩ := ArtinAllFieldsProofs.OrderLiftingStep.exists_unram H
  obtain ⟨x₁, e₁, f₁, h1, h2, h3, h4⟩ := Hy.exists_step_unram hU
  exact ⟨x₁, e₁, f₁, h1, fun g hg => ArtinAllFieldsProofs.OrderLiftingStep.cong_trans Ideal.mul_le_left (h2 g hg) (hyx g hg), h3, h4⟩

end ArtinAllFieldsProofs.EventuallyFullOrder
