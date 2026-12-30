import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.LowerBoundTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.RankUpperBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.LargeIndexMember

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem add_le_add_of_mul_bounds {m r a s d b e : ℕ} (hm : 0 < m) (h : m * r + 1 + m * a ≤ m * s + (m * d + e) + 1)
    (he : e * (b + 1) ≤ b * m) : r + a ≤ s + d := by
  have h1 : e < m := by
    by_contra h1
    have := Nat.mul_le_mul_right (b + 1) (not_lt.1 h1)
    nlinarith
  have h2 : m * (r + a) < m * (s + d + 1) := by nlinarith
  exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left h2)
theorem exists_sum_le_mul_card_filter_add {b m : ℕ} (J : Finset (Fin b)) (P : Fin b → Prop) [DecidablePred P] (f : Fin b → ℕ)
    (h1 : ∀ j : Fin b, f j ≤ m) (h2 : ∀ j ∈ J.filter fun j => ¬ P j, f j * (b + 1) ≤ m) :
    ∃ e : ℕ, ∑ j ∈ J, f j ≤ m * (J.filter P).card + e ∧ e * (b + 1) ≤ b * m := by
  refine ⟨∑ j ∈ J.filter fun j => ¬ P j, f j, ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not J P, mul_comm]
    exact Nat.add_le_add_right (Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j) _
  · rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (Nat.mul_le_mul_right _ ?_)
    simpa using Finset.card_le_univ (J.filter fun j => ¬ P j)
variable (p) in
theorem rank_upper_bound_of_levelTrees (hL : LevelTrees p) (h1 : OneCaseStatement p) (hK : LevelKernelGroupsProperty p) (hD : InvertedEdgeVanishes p) : B_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' ho hle hn a b V C ρ hV hC hh
  have := compactSpace_ker_of_continuous p H.2.1
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hoN).isCompact
  obtain ⟨D, hS, hc, ⟨i0⟩, hI⟩ := exists_connected_level_graphDatum hL h1 hp H ho hle hn hV hC
  have d1 := (hD hp Γ E π g n α β x H N N' ho hle hn).1
  have k1 := (hK hp Γ E π g n α β x H N hoN).1
  have hO : ∀ W : Subgroup N, Fam p W → (Op p N).subgroupOf N ≤ W := fun W hW s hs =>
    (mem_proPResidual_iff.1 hs).2 W hW.1 hW.2.1 hW.2.2
  have : ((Op p N).subgroupOf N).Normal := ⟨fun s hs t => conj_mem_proPResidual (Subgroup.le_normalizer t.2) hs⟩
  choose y hy using fun i : Fin a => exists_generators_of_hasCharacterRank hO (hasCharacterRank_subgroupOf (stabiliserImage_le N (V i)) (hh i))
  obtain ⟨U, hU, hb⟩ := exists_family_member_large_index (p := p) D.R ((Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j)).filter
    fun j : Fin b => ¬ Im p N (C j) = Op p N) b fun j hj => by
      obtain ⟨c, h2, h3⟩ := SetLike.not_le_iff_exists.1 (mt stabiliserImage_eq_proPResidual_iff.2 (Finset.mem_filter.1 hj).2)
      refine ⟨⟨c, h2.1⟩, hS.mem_edgeStabiliser_iff_conj_eq.2 (mem_normaliser_iff_conj_eq.1 h2.2), ?_⟩
      by_contra h4
      push Not at h4
      exact h3 (k1 c b (Subgroup.le_normalizer h2.1)
        (mem_proPResidual_iff.2 ⟨N.pow_mem h2.1 _, fun W w1 w2 w3 => h4 W ⟨w1, w2, w3⟩⟩))
  have k := character_rank_upper_bound (J := Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j)) (y := y) hc hU hO
    (fun i A W hW l hA s hs => hy i A W hW l hA (by
      rw [hS.st] at hs
      exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_sup_left ⟨s.2, hs⟩)))
    (fun j hj t ht => (hS.fixes_or_swaps ht).resolve_right fun h => (Finset.mem_filter.1 hj).2 ((hI j).2 ⟨t, ht, h⟩))
    (fun j hj => by
      have hj' : Inv π x N N' (C j) := by simpa using hj
      obtain ⟨t, ht, h⟩ := (hI j).1 hj'
      exact ⟨t, stabiliserImage_eq_proPResidual_iff.1 (d1 _ hj') ⟨t.2, mem_normaliser_iff_conj_eq.2 (hS.mem_edgeStabiliser_iff_conj_eq.1 ht)⟩, h⟩) i0
    (card_characters_open_subgroup_of_subgroup H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 hoN hU.2.1)
  have hm : U.index ≠ 0 := by
    obtain ⟨l, hl⟩ := hU.2.2
    rw [hl]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨e, e1, e2⟩ := exists_sum_le_mul_card_filter_add _ _ (fun j : Fin b => (U ⊔ D.R j).index)
    (fun j => Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Subgroup.index_dvd_of_le le_sup_left)) hb
  rw [Finset.filter_filter] at e1
  refine add_le_add_of_mul_bounds (Nat.pos_of_ne_zero hm) ?_ e2
  rw [mul_assoc] at k
  omega
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
