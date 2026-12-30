import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EventuallyFullOrder
open ArtinSoluble ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem exists_full_level {M₂ : Subgroup (𝔾 p)} (hM : IsOpen (M₂ : Set (𝔾 p))) (A : D.Cls) :
    ∃ S₀ : A.Level, ∀ S : A.Level, S₀ ≤ S → Fills D M₂ S.1.set := by
  have : Finite (𝔾 p ⧸ M₂) := Subgroup.quotient_finite_of_isOpen M₂ hM
  have hc : ∀ c : 𝔾 p ⧸ M₂, ∃ W : Set (Place p), W.Finite ∧ W ⊆ A.set ∧ ∀ g ∈ D.Γ, (g : 𝔾 p ⧸ M₂) = c →
      ∃ w ∈ W, w.I ≤ M₂ ∧ ∃ φ, w.IsFrobQ φ ∧ g⁻¹ * φ ∈ M₂ := by
    intro c
    by_cases h : ∃ g₀ ∈ D.Γ, (g₀ : 𝔾 p ⧸ M₂) = c
    · obtain ⟨g₀, hg₀, rfl⟩ := h
      obtain ⟨w, hw, -, hI, φ, hφ, hm⟩ := A.dense g₀ hg₀ ⟨M₂, hM⟩ ∅ Set.finite_empty
      refine ⟨{w}, Set.finite_singleton w, Set.singleton_subset_iff.2 hw, fun g _ e => ⟨w, rfl, hI, φ, hφ, ?_⟩⟩
      simpa [mul_assoc] using mul_mem (QuotientGroup.eq.1 e) hm
    · exact ⟨∅, Set.finite_empty, Set.empty_subset _, fun g hg e => absurd ⟨g, hg, e⟩ h⟩
  choose W hfin hsub hW using hc
  let T : Set (Place p) := pPlaces p ∪ ⋃ c, ⋃ w ∈ W c, w.prime D.F.toSubgroup
  have hT : IsStable D.F T := by
    intro g hg x hx
    rcases hx with hx | hx
    · exact Or.inl ((Place.char_smul g x).trans hx)
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨c, w, hw, k, hk, rfl⟩ := hx
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨c, w, hw, g * k, mul_mem hg hk, mul_smul g k w⟩
  have hchar : (Place.char '' T).Finite := by
    refine (((Set.finite_iUnion hfin).image Place.char).insert (p : (↑NatHyperfilter : Filter ℕ).Germ ℕ)).subset ?_
    rintro _ ⟨x, hx | hx, rfl⟩
    · exact Or.inl hx
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨c, w, hw, k, -, rfl⟩ := hx
      exact Or.inr ⟨w, Set.mem_iUnion.2 ⟨c, hw⟩, (Place.char_smul k w).symm⟩
  have hA : ∀ w ∈ T, w ∈ pPlaces p ∨ w ∈ A.set := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨c, w, hw, k, hk, rfl⟩ := hx
      exact Or.inr (A.stable k hk w (hsub c hw))
  let S₀ : A.Level :=
    ⟨⟨T, ⟨⟨fun g hg => hT g (D.K_le_F hg), hchar⟩, Set.subset_union_left⟩⟩, ⟨hT, hA⟩⟩
  refine ⟨S₀, fun S hS g hg => ?_⟩
  obtain ⟨w, hw, hI, hφ⟩ := hW (g : 𝔾 p ⧸ M₂) g hg rfl
  have hwT : w ∈ T := Or.inr (Set.mem_iUnion₂.2 ⟨(g : 𝔾 p ⧸ M₂), w,
    Set.mem_iUnion.2 ⟨hw, 1, one_mem _, one_smul _ w⟩⟩)
  exact ⟨w, hS hwT, A.moving w (hsub _ hw), A.split w (hsub _ hw), hI, hφ⟩

end ArtinAllFieldsProofs.EventuallyFullOrder
