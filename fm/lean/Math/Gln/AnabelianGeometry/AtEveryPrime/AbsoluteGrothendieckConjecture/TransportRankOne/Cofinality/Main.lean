import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Chain
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements


namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
variable (p : ℕ) [Fact p.Prime]

theorem cofinality_holds_atEveryPrime : Cof_Of_atEveryPrime p := by
  intro hE hS X M k hM W hW
  have hPP : ProP p X.F := X.hyp.1.2.2.1
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW W.one_mem
  set N0 : Subgroup X.F := K.toSubgroup with hN0
  have hN0o : IsOpen (N0 : Set X.F) := K.isOpen'
  haveI hN0n : N0.Normal := K.isNormal'
  obtain ⟨n, hn⟩ := hPP N0 hN0o hN0n
  haveI : N0.FiniteIndex := ⟨by rw [hn]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hQp : IsPGroup p (X.F ⧸ N0) := IsPGroup.of_card (n := n) (by rw [← hn]; rfl)
  let f : X.F →* X.F ⧸ N0 := QuotientGroup.mk' N0
  let Q : ℕ → Subgroup (X.F ⧸ N0) := fun j => (f.comp (M j).V.subtype).range
  have hQanti : ∀ j m, Q (j + m) ≤ Q j := by
    rintro j m _ ⟨v, rfl⟩
    exact ⟨⟨v.1, levelChain_add_le_atEveryPrime hM j m v.2⟩, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, ∀ j, Nat.card (Q L) ≤ Nat.card (Q j) := by
    obtain ⟨L, hL⟩ := Nat.sInf_mem (s := Set.range fun j => Nat.card (Q j)) ⟨_, 0, rfl⟩
    refine ⟨L, fun j => ?_⟩
    have hL' : Nat.card (Q L) = sInf (Set.range fun j => Nat.card (Q j)) := hL
    rw [hL']
    exact Nat.sInf_le ⟨j, rfl⟩
  have hQeq : ∀ m, Q (L + m) = Q L := fun m => Subgroup.eq_of_le_of_card_ge (hQanti L m) (hL _)
  by_cases hbot : Q L = ⊥
  · refine ⟨L, fun v hv => hK ?_⟩
    have h1 : f v ∈ Q L := ⟨⟨v, hv⟩, rfl⟩
    rw [hbot] at h1
    exact (QuotientGroup.eq_one_iff v).1 (Subgroup.mem_bot.1 h1)
  exfalso
  haveI : Nontrivial (Q L) := (Subgroup.nontrivial_iff_ne_bot _).2 hbot
  obtain ⟨q, χ, hχ⟩ := exists_hom_zmod_ne_one_of_pGroup p (hQp.to_subgroup (Q L))
  let g : (M L).V →* Multiplicative (ZMod (p ^ 1)) := χ.comp (f.comp (M L).V.subtype).rangeRestrict
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨{v : (M L).V | (x : X.F)⁻¹ * v ∈ N0},
      hN0o.preimage ((continuous_const.mul continuous_id).comp continuous_subtype_val), ?_, ?_⟩
    · show (x : X.F)⁻¹ * x ∈ N0
      rw [inv_mul_cancel]; exact N0.one_mem
    · intro x' hx'
      show χ _ = χ _
      congr 1
      exact Subtype.ext (QuotientGroup.eq.2 hx').symm
  obtain ⟨l, hl, hlmod⟩ := exists_padic_lift_hom_mod_prime (M L).ex.2.1 g hg
  haveI : CompactSpace (M L).V :=
    isCompact_iff_compactSpace.mp ((M L).V.isClosed_of_isOpen (M L).ex.1).isCompact
  let t : ℕ → Set (M L).V := fun m => {v | (v : X.F) ∈ (M (L + m)).V ∧ g v ≠ 1}
  have htcl : ∀ m, IsClosed (t m) := fun m =>
    (((M (L + m)).V.isClosed_of_isOpen (M (L + m)).ex.1).preimage continuous_subtype_val).inter
      (hg.isOpen_fiber 1).isClosed_compl
  have htd : ∀ m, t (m + 1) ⊆ t m := fun m v hv => ⟨levelChain_add_le_atEveryPrime hM (L + m) 1 hv.1, hv.2⟩
  have htn : ∀ m, (t m).Nonempty := by
    intro m
    have hq : (q : X.F ⧸ N0) ∈ Q (L + m) := by rw [hQeq m]; exact q.2
    obtain ⟨w, hw⟩ := hq
    refine ⟨⟨w.1, levelChain_add_le_atEveryPrime hM L m w.2⟩, w.2, ?_⟩
    have : (f.comp (M L).V.subtype).rangeRestrict ⟨w.1, levelChain_add_le_atEveryPrime hM L m w.2⟩ = q := Subtype.ext hw
    show χ _ ≠ 1
    rw [this]; exact hχ
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  have hyall : ∀ j, (y : X.F) ∈ (M j).V := fun j => by
    have h1 := (Set.mem_iInter.1 hy j).1
    rw [Nat.add_comm] at h1
    exact levelChain_add_le_atEveryPrime hM j L h1
  have h0 := levelChain_hom_eq_zero_atEveryPrime hE hS hM hyall L l hl
  apply (Set.mem_iInter.1 hy 0).2
  rw [← ofAdd_toAdd (g y), ← hlmod y, h0, map_zero, ofAdd_zero]

end AbsoluteGrothendieck.TransportRankOne.Cof
