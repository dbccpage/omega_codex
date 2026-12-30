import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
open Classical Pointwise ArtinGalois.TFan Filter Topology

theorem ArtinGalois.TFanR.koecherCellSubsetVertices_holds : ArtinGalois.TFanR.KoecherCellSubsetVertices := by
  unfold ArtinGalois.TFanR.KoecherCellSubsetVertices
  intro E _ _ _ Ω S h F hF
  obtain ⟨hne, ℓ, hℓ, hFeq⟩ := hF
  have hFS : (↑F : Set E) ⊆ S := by rw [hFeq]; exact fun s hs => hs.1
  have hFΩ : (↑F : Set E) ⊆ Ω := hFS.trans h.sub
  refine ⟨⟨hne, hFΩ, ?_⟩, ?_⟩
  · obtain ⟨v₀, hv₀⟩ := hne
    have hv₀' : v₀ ∈ {s | s ∈ S ∧ ∀ t ∈ S, ℓ s ≤ ℓ t} := hFeq ▸ (Finset.mem_coe.2 hv₀)
    have hpos : 0 < ℓ v₀ := hℓ v₀ (subset_closure (hFΩ hv₀))
      (fun e => h.cone.2.2.2.1 (e ▸ hFΩ hv₀))
    intro h0
    let A : AffineSubspace ℝ E :=
      { carrier := {x | ℓ x = ℓ v₀}
        smul_vsub_vadd_mem' := by
          intro c u v w hu hv hw
          simp only [Set.mem_setOf_eq, vsub_eq_sub, vadd_eq_add, map_add, map_sub, map_smul] at hu hv hw ⊢
          simp [hu, hv, hw] }
    have key : ∀ x ∈ affineSpan ℝ (↑F : Set E), ℓ x = ℓ v₀ := by
      intro x hx
      have hle : affineSpan ℝ (↑F : Set E) ≤ A := by
        rw [affineSpan_le]
        intro y hy
        have hy' : y ∈ {s | s ∈ S ∧ ∀ t ∈ S, ℓ s ≤ ℓ t} := hFeq ▸ hy
        exact le_antisymm (hy'.2 v₀ hv₀'.1) (hv₀'.2 y hy'.1)
      exact hle hx
    have := key 0 h0
    simp at this
    linarith
  · intro v hv hc
    apply h.cpos v (hFS hv)
    refine convexHull_mono ?_ hc
    intro w hw
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hw ⊢
    exact ⟨hFS hw.1, hw.2⟩
