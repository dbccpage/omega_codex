import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.BoundStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.GeneratorBoundStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FrattiniIndexBound
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FromOrderBound

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniQuotientOrderProof

open B FrattiniFrame FrattiniQuotientBounds GeneratorCountBound AbstractFrattiniIndex

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ)

lemma afr_le_frattiniSeries_map_mk (U : Subgroup G) [U.Normal] :
    ∀ j, afr (G ⧸ U) l j ≤ (frattiniSeries₂ G l j).map (QuotientGroup.mk' U)
  | 0 => by
    rw [afr, frattiniSeries₂, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective U)]
  | j + 1 => by
    have ih := afr_le_frattiniSeries_map_mk U j
    have hn : ((frattiniSeries₂ G l (j + 1)).map (QuotientGroup.mk' U)).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective U)
    rw [afr]
    refine Subgroup.normalClosure_le_normal ?_
    have hsub : ∀ z ∈ ({x | ∃ y ∈ frattiniSeries₂ G l j, x = y ^ l} ∪
        {x | ∃ a ∈ frattiniSeries₂ G l j, ∃ c ∈ frattiniSeries₂ G l j, x = a * c * a⁻¹ * c⁻¹}), z ∈ frattiniSeries₂ G l (j + 1) :=
      fun z hz => by
        rw [frattiniSeries₂]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hz)
    rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
    · obtain ⟨y', hy', rfl⟩ := ih hy
      exact ⟨y' ^ l, hsub _ (Or.inl ⟨y', hy', rfl⟩), by simp⟩
    · obtain ⟨a', ha', rfl⟩ := ih ha
      obtain ⟨c', hc', rfl⟩ := ih hc
      exact ⟨a' * c' * a'⁻¹ * c'⁻¹, hsub _ (Or.inr ⟨a', ha', c', hc', rfl⟩), by simp⟩

open Classical in
lemma gen_quot (U : Subgroup G) [U.Normal] (hU : IsOpen (U : Set G)) {d : ℕ} (x : Fin d → G)
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G)) :
    Subgroup.closure (((Finset.univ.image (fun i => QuotientGroup.mk' U (x i))) :
      Finset (G ⧸ U)) : Set (G ⧸ U)) = ⊤ := by
  classical
  have hdisc : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  set K := Subgroup.closure (Set.range x)
  set V := (K.map (QuotientGroup.mk' U)).comap (QuotientGroup.mk' U)
  have hVo : IsOpen (V : Set G) :=
    (isOpen_discrete ((K.map (QuotientGroup.mk' U) : Subgroup (G ⧸ U)) : Set (G ⧸ U))).preimage
      continuous_quot_mk
  have hVc : IsClosed (V : Set G) := Subgroup.isClosed_of_isOpen V hVo
  have hKV : (K : Set G) ⊆ V := Subgroup.le_comap_map _ K
  have hV : ∀ g : G, g ∈ V := fun g => by
    have := closure_minimal hKV hVc
    rw [hx.closure_eq] at this
    exact this (Set.mem_univ g)
  have himg : ((Finset.univ.image (fun i => QuotientGroup.mk' U (x i)) : Finset (G ⧸ U)) :
      Set (G ⧸ U)) = (QuotientGroup.mk' U) '' Set.range x := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  rw [himg, ← MonoidHom.map_closure, eq_top_iff]
  intro γ _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U γ
  exact hV g

open Classical in
lemma card_quot_le [CompactSpace G] (J d : ℕ) (hl : 0 < l) (hU : IsOpen (frattiniSeries₂ G l J : Set G))
    (x : Fin d → G) (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G)) :
    Nat.card (G ⧸ frattiniSeries₂ G l J) ≤ fb d l J := by
  have : Finite (G ⧸ frattiniSeries₂ G l J) := Subgroup.quotient_finite_of_isOpen _ hU
  have hS := gen_quot (frattiniSeries₂ G l J) hU x hx
  have hd : (Finset.univ.image (fun i => QuotientGroup.mk' (frattiniSeries₂ G l J) (x i))).card ≤ d :=
    Finset.card_image_le.trans (by simp)
  have h := index_afr_le_fb (G ⧸ frattiniSeries₂ G l J) l d hl _ hS hd J
  have hb : afr (G ⧸ frattiniSeries₂ G l J) l J = ⊥ :=
    le_bot_iff.mp ((afr_le_frattiniSeries_map_mk l (frattiniSeries₂ G l J) J).trans (by rw [QuotientGroup.map_mk'_self]))
  rwa [hb, Subgroup.index_bot] at h

theorem frattiniQuotientOrderBound_of_open_of_generators (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hGen : TopologicalGeneratorBound) : FrattiniQuotientOrderBound := by
  intro p g l t j
  refine ⟨fb (2 * g + t) l j, ?_⟩
  intro k L A _ _ _ _ _ T hB
  obtain ⟨hk, hc, hp, -, hl, hlk, hL, -, hA, hAL, hT, -⟩ := id hB
  have hcpt : CompactSpace (towerGaloisGroup₂ k L A l T) :=
    (galois_towerGroup_isProL k L A l T ⟨hk, hL, hA, hAL, hl, hlk⟩).2.1
  obtain ⟨x, hx⟩ := hGen p g l t k L A T hB
  exact card_quot_le l j _ hl.pos
    (hOp k L A p l hk hc hp hl (LevelZeroFinitenessProof.l_ne_p hlk) hL hA hAL T hT j) x hx

theorem levelZeroFiniteness_of_generator_and_torsion_bounds (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hGen : TopologicalGeneratorBound) (hRk : PicardTorsionOrderBound) :
    LevelZeroFiniteness.Fin0Leaf :=
  LevelZeroFinitenessProof.fin0Leaf_of hOp (frattiniQuotientOrderBound_of_open_of_generators hOp hGen) hRk

end FrattiniQuotientOrderProof
end G
end PadicSections
