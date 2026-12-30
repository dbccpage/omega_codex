import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.UpperBoundTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Counting.GraphBound

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂ (character_rank_upper_bound add_le_add_of_mul_bounds natCard_multiplicative_zmod equivariantCosetFunction equivariantCosetFunction_mul eq_top_of_isPGroup_of_characters_trivial_via_frattini exists_generators_of_hasCharacterRank mul_quotient_out_inv_mem exists_points_separating_characters exists_family_member_large_index exists_sum_le_mul_card_filter_add eq_zero_of_edge_differences_eq_zero)
end AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem card_locallyConstant_characters_eq₂ (hR : OpenSubgroupRank p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (h1 : n = 0) (h2 : 3 ≤ 2 * g + n) (h : ProfiniteSurfaceGroupLocal.PreAll α β x) {N : Subgroup F} (hN : IsOpen (N : Set F))
    {U : Subgroup N} (hU : IsOpen (U : Set N)) :
    Nat.card {χ : U →* Multiplicative (ZMod p) // IsLocallyConstant χ} =
      p ^ (U.index * N.index * (2 * g + n - 2) + 2) := by
  have k := (hR F g n α β x (U.map N.subtype) (U.map N.subtype) h1 h2 h
    (hN.isOpenEmbedding_subtypeVal.isOpenMap _ hU) (proPResidual_le₂ _) le_rfl).2
  have k2 := card_characters_subgroupOf_eq (p := p) (Subgroup.map_subtype_le U) fun _ => False
  have e : (U.map N.subtype).subgroupOf N = U := Subgroup.comap_map_eq_self_of_injective N.subtype_injective U
  rw [Subgroup.index_map_subtype] at k
  rw [e] at k2
  simpa [k] using k2
open Classical in
theorem level_rank_index_bound (hR : OpenSubgroupRank p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (hD : InvertedEdgeVanishes p) (hp : p ≠ 2)
    {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N' : Subgroup π.ker} {a b : ℕ} {V : Fin a → Subgroup π.ker}
    {C : Fin b → Subgroup π.ker} {ρ : Fin a → ℕ} (H : IsClosedSurfaceWeightExtension p π α β x) [Fact (HasFiniteProcyclicOrbit π N')]
    (ho : IsOpen (N' : Set π.ker)) (hle : N' ≤ N) (hn : N ≤ nz N') (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C)
    (hh : ∀ i : Fin a, HasCharacterRank p (Op p N) (Im p N (V i)) (ρ i)) :
    ∃ D : GraphActionData N a b, Sp (LevelVertices₂ π x N') (LevelEdges₂ π x N') V C D ∧ ∀ U : Subgroup N, Fam p U →
      U.index * N.index * (2 * g + n - 2) + 2 + U.index * a ≤ U.index * ∑ i : Fin a, ρ i +
        ∑ j ∈ Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j), (U ⊔ D.R j).index + 1 := by
  have := compactSpace_ker_of_continuous p H.2.1
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hoN).isCompact
  obtain ⟨D, hS, hc, ⟨i0⟩, hI⟩ := exists_quotientGraph_data hL h1 hp H ho hle hn hV hC
  have d1 := (hD hp Γ E π g n α β x H N N' ho hle hn).1
  have hO : ∀ W : Subgroup N, Fam p W → (Op p N).subgroupOf N ≤ W := fun W hW s hs =>
    (mem_proPResidual_iff.1 hs).2 W hW.1 hW.2.1 hW.2.2
  have : ((Op p N).subgroupOf N).Normal := ⟨fun s hs t => conj_mem_proPResidual (Subgroup.le_normalizer t.2) hs⟩
  choose y hy using fun i : Fin a => exists_generators_of_hasCharacterRank hO (hasCharacterRank_subgroupOf (stabiliserImage_le N (V i)) (hh i))
  exact ⟨D, hS, fun U hU => character_rank_upper_bound (J := Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j)) (y := y) hc hU hO
    (fun i A W hW l hA s hs => hy i A W hW l hA (by
      rw [hS.st] at hs
      exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_sup_left ⟨s.2, hs⟩)))
    (fun j hj t ht => (hS.fixes_or_swaps ht).resolve_right fun h => (Finset.mem_filter.1 hj).2 ((hI j).2 ⟨t, ht, h⟩))
    (fun j hj => by
      have hj' : Inv π x N N' (C j) := by simpa using hj
      obtain ⟨t, ht, h⟩ := (hI j).1 hj'
      exact ⟨t, stabiliserImage_eq_proPResidual_iff.1 (d1 _ hj') ⟨t.2, mem_normaliser_iff_conj_eq.2 (hS.mem_edgeStabiliser_iff_conj_eq.1 ht)⟩, h⟩) i0
    (card_locallyConstant_characters_eq₂ hR H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 hoN hU.2.1)⟩
variable (p) in
theorem rankBound_of_normalizerNoPTorsion (hR : OpenSubgroupRank p) (hT : NormalizerModResidualNoPTorsion p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (hD : InvertedEdgeVanishes p) : B_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' _ ho hle hn a b V C ρ hV hC hh
  have := compactSpace_ker_of_continuous p H.2.1
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hoN).isCompact
  obtain ⟨D, hS, k0⟩ := level_rank_index_bound hR hL h1 hD hp H ho hle hn hV hC hh
  have k1 := hT hp Γ E π g n α β x H N hoN
  obtain ⟨U, hU, hb⟩ := exists_family_member_large_index (p := p) D.R ((Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j)).filter
    fun j : Fin b => ¬ Im p N (C j) = Op p N) b fun j hj => by
      obtain ⟨c, h2, h3⟩ := SetLike.not_le_iff_exists.1 (mt stabiliserImage_eq_proPResidual_iff.2 (Finset.mem_filter.1 hj).2)
      refine ⟨⟨c, h2.1⟩, hS.mem_edgeStabiliser_iff_conj_eq.2 (mem_normaliser_iff_conj_eq.1 h2.2), ?_⟩
      by_contra h4
      push Not at h4
      exact h3 (k1 c b (Subgroup.le_normalizer h2.1)
        (mem_proPResidual_iff.2 ⟨N.pow_mem h2.1 _, fun W w1 w2 w3 => h4 W ⟨w1, w2, w3⟩⟩))
  have k := k0 U hU
  have hm : U.index ≠ 0 := by
    obtain ⟨l, hl⟩ := hU.2.2
    rw [hl]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨e, e1, e2⟩ := exists_sum_le_mul_card_filter_add _ _ (fun j : Fin b => (U ⊔ D.R j).index)
    (fun j => Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Subgroup.index_dvd_of_le le_sup_left)) hb
  rw [Finset.filter_filter] at e1
  refine add_le_add_of_mul_bounds (Nat.pos_of_ne_zero hm) ?_ e2
  rw [mul_assoc] at k
  omega
variable (p) in
theorem rankBound_variant_of_levelTrees (hR : OpenSubgroupRank p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (hD : InvertedEdgeVanishes p) : B1_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' _ ho hle hn a b V C ρ hV hC hh
  obtain ⟨D, -, k0⟩ := level_rank_index_bound hR hL h1 hD hp H ho hle hn hV hC hh
  have k := k0 ⊤ ⟨inferInstance, isOpen_univ, 0, by simp⟩
  simp only [top_sup_eq, Subgroup.index_top, one_mul, Finset.sum_const, smul_eq_mul, mul_one] at k
  omega
end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
