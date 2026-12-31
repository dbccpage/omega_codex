import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Steps.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Normalizer

noncomputable section
namespace ProPGrothendieck.SO.W
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier Filter
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem image_mem_nhds_one_of_isOpen_range {E X : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group X] [TopologicalSpace X] [T2Space X] {π : E →* X} (c : Continuous π) (d : IsOpen (π.range : Set X)) : ∀ S ∈ nhds 1, π '' S ∈ nhds 1 := fun S m =>
  have c' : Continuous π.rangeRestrict := c.subtype_mk _
  map_one π ▸ (d.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c'.isClosedMap.isQuotientMap c' π.rangeRestrict_surjective)).isOpenMap).image_mem_nhds m
theorem relIndex_ne_zero_of_eventually_mem₂ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {D Γ : Subgroup E} (c : IsClosed (Γ : Set E)) (h : ∀ᶠ e in nhds 1, e ∈ Γ → e ∈ D) : D.relIndex Γ ≠ 0 :=
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 c.isCompact
  have := (D.subgroupOf Γ).quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ (g := 1) (((continuous_subtype_val.tendsto 1).eventually h).mono fun e h => h e.2))
  Subgroup.index_ne_zero_of_finite
theorem vertexCusp_normalizesUnramifiedExtension : VF' NormalizesUnramifiedExtension := by
  rintro p _ F _ _ _ _ _ _ k n g G x p2 pr hG hR E _ _ _ _ _ j κ Γ ⟨K, Ω, _, _, _, _, _, A, _, π, pt, ⟨cπ, oπ, cΓ, nΓ, le, fi⟩, cj, ij, kπ, hκ, ie⟩ u cu kp u1 v
  obtain ⟨M, ι, N, j', κ', b1, b2, b3, b4, b5, cN, ⟨a1, -, a3⟩, s1, s2, ev, b9⟩ := vertexCusp_b p F k n g G x p2 pr hG hR E j κ u cj ij hκ cu kp u1 v
  have kj := fun q => kπ.ge ⟨q, rfl⟩
  have w : ∀ q e, π (j q * e) = π e := fun q e => (map_mul ..).trans (mul_eq_right.2 (kj q).1)
  refine ⟨M, ι, N, j', κ', b1, b2, b3, b4, b5, cN, ⟨K, Ω, _, ‹_›, _, _, ‹_›, A, ‹_›, π.comp N.subtype, pt, ⟨cπ.comp continuous_subtype_val, Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (image_mem_nhds_one_of_isOpen_range cπ oπ _ ev) (by
      rintro _ ⟨e, ⟨q, m⟩, rfl⟩; exact ⟨⟨_, m⟩, w q e⟩)), cΓ.preimage continuous_subtype_val, inferInstance, by rintro _ ⟨e, m, rfl⟩; exact le ⟨e, m, rfl⟩, Subgroup.relIndex_ne_zero_trans (by
      rw [← Subgroup.relIndex_comap]; exact relIndex_ne_zero_of_eventually_mem₂ cΓ (ev.mono fun e ⟨q, m⟩ o => ⟨⟨_, m⟩, Γ.mul_mem (kj q).2 o, w q e⟩)) fi⟩, continuous_induced_rng.2 ((cj.comp b1).congr fun q => (a1 q).symm),
    fun a b h => b2 (ij (by rw [← a1, h, a1])), le_antisymm (fun e m => ?_) (by rintro _ ⟨q, rfl⟩; exact show (j' q).1 ∈ π.ker ⊓ Γ from a1 q ▸ kj _), fun e q => Subtype.ext (by simp [a1, ← s1, hκ]), fun d m o => ?_⟩, s1, s2, ev, b9⟩
  · obtain ⟨q, h⟩ := kπ.le (show e.1 ∈ π.ker ⊓ Γ from m)
    obtain ⟨q, rfl⟩ := a3 e q (MulEquiv.ext fun y => ij (by simp [hκ, h]))
    exact ⟨q, Subtype.ext ((a1 q).trans h)⟩
  obtain ⟨q, h⟩ := ie d m o
  obtain ⟨q, rfl⟩ := a3 d q h.symm
  exact ⟨q, MulEquiv.ext fun y => b2 (by simp [← s1, ← h])⟩
end ProPGrothendieck.SO.W
