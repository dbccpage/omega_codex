import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.LowerBoundTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Counting.CollapsedVertices

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂ (GraphActionData Fam Sp character_rank_lower_bound charactersKilling conjSubgroup_conjSubgroup_coe_mul graphDatum_connected_of_invariant card_characters_subgroupOf_eq exists_const_edge_difference_antisymm isOpen_normalCore_of_isOpen₃ character_eq_one_of_procyclic exists_oriented_edge_function)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂ (characterExtendZero characterExtendZero_mul characterExtendZero_of_mem characterExtendZero_inj characterExtendZero_map_mul characterExtendZero_one characterExtendZero_eq_zero_iff Exa_of_exists_potential fam_chr openNormalFamily_inf openNormalFamily_of_pow_mem fam_pow)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂ (conjIntoHom characterCount_key exists_open_normal_character_vanishes exists_locallyConstant_character_eq isClosed_normaliser_of_isClosed card_characters_open_subgroup card_characters_open_subgroup_of_subgroup rightInvarianceSubgroup rightInvarianceSubgroup_le rightInvarianceSubgroup_out hasCharacterRank_subgroupOf exists_equivariant_invariant_function)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂ (exists_equivariant_function_of_character exists_Dt_Sp_of_invariant_families exists_character_with_vertex_edge_values character_conj_eq_of_eq_on_generator)
end AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting.GraphBoundData
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂.GraphActionData (Con InvariantFamilyCondition FixesEnds R St SwapsEnds e1 e2 i1 i2 mk n1)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂.GraphActionData (n2)
end AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting.GraphBoundData
namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting.Sp
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂.Sp (ac av fixes_or_swaps ends exc exists_eq_conj_vertex fn fx key l1 l2 m1)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂.Sp (m2 mem_edgeStabiliser_iff_conj_eq mk ne r rc rv st swapsEnds_iff un)
end AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting.Sp

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
end
section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N' : Subgroup π.ker} {a b : ℕ} {V : Fin a → Subgroup π.ker}
    {C : Fin b → Subgroup π.ker}
theorem exists_quotientGraph_data (hL : LevelTrees p) (h1 : OneCaseStatement p) (hp : p ≠ 2) (H : IsClosedSurfaceWeightExtension p π α β x) [Fact (HasFiniteProcyclicOrbit π N')]
    (ho : IsOpen (N' : Set π.ker))
    (hle : N' ≤ N) (hn : N ≤ nz N') (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) :
    ∃ D : GraphActionData N a b, Sp (LevelVertices₂ π x N') (LevelEdges₂ π x N') V C D ∧ D.Con p ∧ Nonempty (Fin a) ∧
      ∀ j : Fin b, Inv π x N N' (C j) ↔ ∃ t ∈ D.R j, D.SwapsEnds j t := by
  obtain ⟨a1, -, -, -, a5, -, -, -, -, -, a11, -, -, r, V0, de, a14, -⟩ := h1 hp Γ E π g n α β x H N' ho
  obtain ⟨D, hD⟩ := exists_Dt_Sp_of_invariant_families hV hC (fun s hs X => (conj_mem_levelVertices_and_levelEdges₂ p hL hp H ho (hn hs) X).1)
    (fun s hs X => (conj_mem_levelVertices_and_levelEdges₂ p hL hp H ho (hn hs) X).2) fun X hX => by
      obtain ⟨V1, v1, V2, v2, ne, l1, l2, k⟩ := a5 X hX
      exact ⟨V1, v1, V2, v2, ne, l1, l2, fun W hW hl => k W hW (by
        rw [inf_eq_left.2 hl]; exact (a1 X (Or.inr (Or.inl hX))).2.1.ne')⟩
  refine ⟨D, hD, graphDatum_connected_of_invariant hD (Subgroup.isOpen_mono hle ho) ho a11, ⟨(hD.exists_eq_conj_vertex (a14 0).1).choose⟩, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, V1, V2, ⟨-, v1, v2, ne, l1, l2⟩, e1, e2⟩
    have ht : (⟨s, hs⟩ : N) ∈ D.R j := hD.mem_edgeStabiliser_iff_conj_eq.2 e1
    refine ⟨_, ht, (hD.fixes_or_swaps ht).resolve_left fun h => ne ?_⟩
    have k : cj s (D.e1 V j) = D.e1 V j ∧ cj s (D.e2 V j) = D.e2 V j := hD.fx.1 h
    rcases hD.un j _ v1 l1 with e | e <;> rw [← e2, e]
    exacts [k.1.symm, k.2.symm]
  · rintro ⟨t, ht, h⟩
    exact ⟨t, t.2, _, _, ⟨hC.1 j, hD.m1 j, hD.m2 j, hD.ne j, hD.l1 j, hD.l2 j⟩, hD.mem_edgeStabiliser_iff_conj_eq.1 ht, (hD.swapsEnds_iff.1 h).2⟩
end
variable (p) in
theorem aw_of_levelTrees_of_oneCuspOpenSubgroup (hR : OpenSubgroupRank p) (hL : LevelTrees p) (h1 : OneCaseStatement p) (hK : LevelKernelGroupsStatement p) (hE : Exa_Cut p) : CompatibleCharactersExtend p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' _ ho hle hn a b V C h hV hC hh
  have := compactSpace_ker_of_continuous p H.2.1
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  have hcN := N.isClosed_of_isOpen hoN
  have : CompactSpace N := isCompact_iff_compactSpace.1 hcN.isCompact
  obtain ⟨D, hD, hc, ⟨i0⟩, hI⟩ := exists_quotientGraph_data hL h1 hp H ho hle hn hV hC
  have he := Exa_of_exists_potential hD hoN ho fun U η => hE hp Γ E π g n α β x H N' U η
  have a1 := (h1 hp Γ E π g n α β x H N' ho).1
  have k1 := (hK hp Γ E π g n α β x H N' ho).2
  choose ν n1 n2 using fun j : Fin b => (k1 _ (hD.m1 j)).2.2.2.2 (C j) (Or.inl (hC.1 j)) (hD.l1 j) N hoN hn
  have fx : ∀ (j : Fin b) (t : (N ⊓ nz (C j) ⊓ nz (D.e1 V j) : Subgroup π.ker)), D.FixesEnds j ⟨t, t.2.1.1⟩ := fun j t =>
    (hD.fixes_or_swaps (hD.mem_edgeStabiliser_iff_conj_eq.2 (mem_normaliser_iff_conj_eq.1 t.2.1.2))).resolve_right fun h =>
      hD.ne j ((mem_normaliser_iff_conj_eq.1 t.2.2).symm.trans (hD.swapsEnds_iff.1 h).2)
  have k := character_rank_lower_bound (J := Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j)) (O := (Op p N').subgroupOf N) hp hc he
    (fun j hj t ht h => (Finset.mem_filter.1 hj).2 ((hI j).2 ⟨t, ht, h⟩)) i0 (fun j => ⟨ν j, (n1 j).1.1⟩)
    (fun j χ χ' e t ht hf => character_conj_eq_of_eq_on_generator (inf_le_left.trans inf_le_left) (hn.trans (normaliser_le_normaliser_proPResidual N'))
      ((hcN.inter (isClosed_normaliser_of_isClosed (a1 _ (Or.inr (Or.inl (hC.1 j)))).1)).inter (isClosed_normaliser_of_isClosed (a1 _ (Or.inl (hD.m1 j))).1))
      (n1 j) (fun s hs => (n2 j s hs).imp fun c hc => ⟨hc.1, (k1 _ (hD.m1 j)).2.2.1 _ hc.2⟩) _ _
      (fun t => (fx j t).1) (fun t => (fx j t).2) χ χ' e t
      ⟨⟨t.2, mem_normaliser_iff_conj_eq.2 (hD.mem_edgeStabiliser_iff_conj_eq.1 ht)⟩, mem_normaliser_iff_conj_eq.2 (hD.fx.1 hf).1⟩)
    (h := h) (fun i => by
      rw [hD.st, ← Subgroup.inf_subgroupOf_left (nz (V i)) N]; exact hasCharacterRank_subgroupOf inf_le_left (hh i))
    (hR _ g n α β x N N H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 hoN (proPResidual_le₂ N) le_rfl).2
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun j : Fin b => Inv π x N N' (C j)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega
end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelCounting
