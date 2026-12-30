import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.ExposedFaces

set_option autoImplicit false

noncomputable section
open Classical

namespace ArtinGaloisProofs.RelativeInteriorFaces

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem main (F : Finset E) : ∀ p ∈ convexHull ℝ (↑F : Set E), ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ),
    (∀ v ∈ F, c ≤ ℓ v) ∧ (∃ v ∈ F, ℓ v = c) ∧
      p ∈ intrinsicInterior ℝ (convexHull ℝ (↑(F.filter (fun v => ℓ v = c)) : Set E)) := by
  induction F using Finset.strongInduction with
  | H F ih =>
  intro p hp
  by_cases hi : p ∈ intrinsicInterior ℝ (convexHull ℝ (↑F : Set E))
  · obtain ⟨v, hv⟩ : F.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hp
    refine ⟨0, 0, fun _ _ => le_rfl, ⟨v, hv, rfl⟩, ?_⟩
    simpa using hi
  · obtain ⟨ℓ₁, h1, a, ha, hlt⟩ := support (convex_convexHull ℝ _) hp hi
    have h1F : ∀ v ∈ F, ℓ₁ p ≤ ℓ₁ v := fun v hv => h1 v (subset_convexHull ℝ _ (Finset.mem_coe.2 hv))
    have hex : ∃ v ∈ F, ¬ ℓ₁ v = ℓ₁ p := by
      by_contra hcon
      have hsub : convexHull ℝ (↑F : Set E) ⊆ {x | ℓ₁ x ≤ ℓ₁ p} :=
        convexHull_min (fun v hv => le_of_eq (by_contra fun h => hcon ⟨v, hv, h⟩))
          (convex_halfSpace_le ℓ₁.toLinearMap.isLinear (ℓ₁ p))
      exact absurd (hsub ha) (not_le.2 hlt)
    have hss : F.filter (fun v => ℓ₁ v = ℓ₁ p) ⊂ F := Finset.filter_ssubset.2 hex
    have hpG := face_hull F ℓ₁ (ℓ₁ p) h1F hp rfl
    obtain ⟨ℓ₂, c₂, h2, ⟨u, hu, hu2⟩, hpi⟩ := ih _ hss p hpG
    obtain ⟨ℓ, c, hc, heq⟩ := compose F ℓ₁ ℓ₂ (ℓ₁ p) c₂ h1F
      (fun v hv he => h2 v (Finset.mem_filter.2 ⟨hv, he⟩))
    have hmem : u ∈ F.filter (fun v => ℓ v = c) := by rw [heq]; exact Finset.mem_filter.2 ⟨hu, hu2⟩
    exact ⟨ℓ, c, hc, ⟨u, (Finset.mem_filter.1 hmem).1, (Finset.mem_filter.1 hmem).2⟩, by rw [heq]; exact hpi⟩

end ArtinGaloisProofs.RelativeInteriorFaces

theorem ArtinGalois.TFanR.koecherRelativeInteriorFace_holds : ArtinGalois.TFanR.KoecherRelativeInteriorFace := by
  unfold ArtinGalois.TFanR.KoecherRelativeInteriorFace
  intro E _ _ _ F p hp
  exact ArtinGaloisProofs.RelativeInteriorFaces.main F p hp
