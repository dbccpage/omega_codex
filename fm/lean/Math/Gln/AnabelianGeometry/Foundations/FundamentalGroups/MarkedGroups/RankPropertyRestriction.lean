import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.RankPropertyTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.RankFormula

noncomputable section

namespace PadicSections
namespace G

open B

def UnramifiedTowerLiftingAndRank : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → S.ncard = 0 →
    CgLift l (towerGaloisGroup₂ k L A l S) ∧ ∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup (towerGaloisGroup₂ k L A l S),
      IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → CgD l H (2 + H.index * m)

def RankSeparationOfLifting : Prop :=
  ∀ (l : ℕ) (D : SdDatum l), l.Prime → sdRes D → CgLift l (DatumQuotientGroup D) →
    (∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) →
      CgD l H ((if D.r = 0 then 2 else 1) + H.index * m)) →
    (∀ i : Fin D.r, quotientPlaceGenerators D i ≠ 1) ∧
    ∀ (i j : Fin D.r) (w : DatumQuotientGroup D),
      (∃ z ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure,
        w * z * w⁻¹ ≠ 1 ∧ w * z * w⁻¹ ∈ (Subgroup.zpowers (quotientPlaceGenerators D j)).topologicalClosure) →
      i = j ∧ w ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure

theorem datum_rankProperty_of_restriction (hK : TowerKummerTheory) (hEb : TowerQuotientByInertia) (hRes : TwResC)
    (hE : UnramifiedTowerLiftingAndRank) (hSep : RankSeparationOfLifting) : TowerDatumRankCondition := by
  intro k L A _ _ _ _ _ l S x z W r Wc de c hc ht hp hf hyp
  have hres := hRes k L A l S x z W r Wc de c hc ht hp hf hyp
  obtain ⟨-, eb, -⟩ := hEb k L A l S x z W r Wc de c hc ht hp hf hyp
  obtain ⟨hT, hx, hz, hW, hWc, hWu, hde, hci⟩ := hyp
  have hl : l.Prime := hT.2.2.2.2.2.1
  have hfin : S.Finite := hT.2.2.2.2.2.2.2.1
  set D := twSdDat l (insert x S) hc ht hp hf r de c
  have hr : (r = 0) ↔ S.ncard = 0 := by
    rw [Set.ncard_eq_zero hfin]
    constructor
    · intro h0; subst h0
      apply Set.eq_empty_of_forall_notMem
      intro V hV
      obtain ⟨i, -, -⟩ := hWu V hV
      exact i.elim0
    · intro h0
      by_contra hne
      obtain ⟨V, hV, -⟩ := hWc ⟨0, Nat.pos_of_ne_zero hne⟩
      rw [h0] at hV; exact hV
  have hLR : CgLift l (towerGaloisGroup₂ k L A l S) ∧ ∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup (towerGaloisGroup₂ k L A l S),
      IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → CgD l H ((if r = 0 then 2 else 1) + H.index * m) := by
    by_cases h0 : S.ncard = 0
    · rw [if_pos (hr.2 h0)]; exact hE k L A l S hT h0
    · rw [if_neg (fun h => h0 (hr.1 h))]
      refine ⟨towerGroup_character_lifting_of_nonempty hK l S hT (by omega), ?_⟩
      exact towerGroup_open_subgroup_rank_of_nonempty hK l S hT (by omega)
  obtain ⟨hL, m, hm, hD⟩ := hLR
  have hL' : CgLift l (DatumQuotientGroup D) := MarkedGroupRankTransport.cgLift_of l eb hL
  have hD' : ∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) →
      CgD l H ((if D.r = 0 then 2 else 1) + H.index * m) := by
    refine ⟨m, hm, fun H hH => ?_⟩
    have := hD _ (MarkedGroupRankProperty.open_map eb H hH)
    rw [MarkedGroupRankProperty.generatorRank_map_iff, MarkedGroupRankProperty.index_map] at this
    exact this
  obtain ⟨h3, h4⟩ := hSep l D hl hres hL' hD'
  exact ⟨hL', hD', h3, h4⟩

end G
end PadicSections

end
