import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.FixedFieldTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.FreeProLCharacters

noncomputable section

namespace PadicSections
namespace G

open B HR MoebiusChainField ChainFixerTower

namespace ChainFixerRank

def eqv (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    CgChar l (⊤ : Subgroup H) ≃ CgChar l H where
  toFun f := ⟨f.1.comp (Subgroup.topEquiv (G := H)).symm.toMonoidHom, by
    have hc : Continuous (fun h : H => ((Subgroup.topEquiv (G := H)).symm h : (⊤ : Subgroup H))) :=
      continuous_id.subtype_mk _
    exact f.2.preimage hc⟩
  invFun f := ⟨f.1.comp (Subgroup.topEquiv (G := H)).toMonoidHom, by
    have hc : Continuous (fun h : (⊤ : Subgroup H) => (Subgroup.topEquiv (G := H) h : H)) :=
      continuous_subtype_val
    exact f.2.preimage hc⟩
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv f := by apply Subtype.ext; ext x; simp

end ChainFixerRank

theorem chainFixerRankTwoLe_holds : ChainFixerRankTwoLe := by
  intro k _ p l n a hy i d x hx
  obtain ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩ := hy
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  let _ := layerConstantAlgebra (ChainFixer l a i)
  have hB : twBase k (RatFunc k) (AlgebraicClosure (RatFunc k)) l := towerBase_ratFunc l hl hl0
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hS := towerHypothesis_cuspPlaces_of_ptNorm hn a ha
  have h3 := ChainFixerLayer.three hn a ha
  have hg0 : IsGenus k (RatFunc k) ((0 : ℕ) : ℤ) := by exact_mod_cast RatFuncGenusZero.isGenus
  have hO := ChainFixerOpen.hc_open a i
  obtain ⟨hF, hfinH, hcard, g, hg, -⟩ := layerGenusFormula_of_isOpen towerKummerTheory_holds kummerCoverHurwitzFormula_holds (ptS a) hB z hz
    hS.1 (by omega) 0 hg0 (ChainFixer l a i) hO
  have h1 := rank_eq_two_mul_genus_add_card_sub_one towerKummerTheory_holds hB z hz (ChainFixer l a i) hO
    (ChainFixerOpen.ci p hp hfin) hfinH g hF hg
  have h2 := card_characters_of_freeProL hl hx
  unfold CgD at h1 h2
  rw [← Nat.card_congr (ChainFixerRank.eqv l (ChainFixer l a i)), h2] at h1
  have hd := Nat.pow_right_injective hl.two_le h1
  have hc : hfinH.toFinset.card = (layerPlaces₂ (ChainFixer l a i)).ncard := (Set.ncard_eq_toFinset_card _ hfinH).symm
  omega

theorem chainFixerFreeProL_holds : ChainFixerFreeProL := chainFixerFreeProL_of chainFixerLayerHyp_holds chainFixerRankTwoLe_holds

end G
end PadicSections
