import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.CharacterBoundDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.CharacterCountBound
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.EulerCharacteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProperCurveRank.HurwitzChain
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open B

theorem card_open_characters_le_pow (hpic : UltralimitFunctionField.PicAll) {K Lb Ab : Type} [Field K] [Field Lb] [Algebra K Lb]
    [Field Ab] [Algebra Lb Ab] (p l n g : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    (hK : IsAlgClosed K) (hch : CharP K p) (Sb : Fin n → HPlace K Lb) (hC : HR.IsHyperbolicCurveData K Lb Ab g Sb)
    (H : Subgroup (towerGaloisGroup₂ K Lb Ab l (Set.range Sb))) (hHo : IsOpen (H : Set (towerGaloisGroup₂ K Lb Ab l (Set.range Sb)))) :
    Finite {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} ∧
      Nat.card {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} ≤
        l ^ (((if n = 0 then 2 else 1 : ℤ) + (H.index : ℤ) * (2 * (g : ℤ) - 2 + n)).toNat) := by
  obtain ⟨hFL, hgL, hinj, hhypS, hA'', halg⟩ := hC
  have hl0 : (l : K) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff K p l] at h0
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h0)
  have hB : twBase K Lb Ab l := ⟨hK, hFL, hA'', halg, hl, hl0⟩
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := K) hl hl0
  have hSfin : (Set.range Sb).Finite := Set.finite_range Sb
  have hSc : (Set.range Sb).ncard = n := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  letI := layerConstantAlgebra H
  by_cases hn : n = 0
  · subst hn
    obtain ⟨hFH, gH, hgH, hfor⟩ := unramifiedLayerHurwitz_of_isOpen towerKummerTheory_holds kummerCoverHurwitzFormula_holds (Set.range Sb) hB z hz
      (Set.range_eq_empty Sb) g hgL H hHo
    have hempty : layerPlaces₂ H = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro V ⟨V₀, ⟨i, -⟩, -⟩
      exact i.elim0
    have hfin : (layerPlaces₂ H).Finite := by rw [hempty]; exact Set.finite_empty
    have hc0 : hfin.toFinset.card = 0 := by
      rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]; exact hempty
    obtain ⟨-, hP⟩ := hpic K (towerLayerField H) p l (gH : ℤ) hK hp hch hl hpl.symm hFH hgH
    rw [Int.toNat_natCast] at hP
    obtain ⟨hf, hle⟩ := genBCStepUpperB_count towerKummerTheory_holds hB z hz H hHo hfin gH hFH hgH hP
    refine ⟨hf, le_trans hle (le_of_eq ?_)⟩
    rw [hc0]
    congr 1
    have hX : (H.index : ℤ) * (2 * (g : ℤ) - 2 + ((0 : ℕ) : ℤ)) = 2 * (gH : ℤ) - 2 := by
      rw [Nat.cast_zero, add_zero]; exact hfor.symm
    rw [if_pos rfl, hX]
    omega
  · obtain ⟨hFH, hfin, hge, gH, hgH, hfor⟩ := layerGenusFormula_of_isOpen towerKummerTheory_holds kummerCoverHurwitzFormula_holds
      (Set.range Sb) hB z hz hSfin (by omega) g hgL H hHo
    obtain ⟨-, hP⟩ := hpic K (towerLayerField H) p l (gH : ℤ) hK hp hch hl hpl.symm hFH hgH
    rw [Int.toNat_natCast] at hP
    obtain ⟨hf, hle⟩ := genBCStepUpperB_count towerKummerTheory_holds hB z hz H hHo hfin gH hFH hgH hP
    refine ⟨hf, le_trans hle (le_of_eq ?_)⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    rw [hSc] at hge hfor
    congr 1
    simp only [if_neg hn]
    have hX : (H.index : ℤ) * (2 * (g : ℤ) - 2 + (n : ℤ)) =
        2 * (gH : ℤ) - 2 + ((layerPlaces₂ H).ncard : ℤ) := hfor.symm
    rw [hX]
    omega

theorem card_characters_openSubgroup_le : ReducedTowerCharacterCountLe := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC0 hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb H hH
  have hK : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineADropBasic_res_algClosed O
  have hch : CharP (IsLocalRing.ResidueField O) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
    have h0 : (p : k₁) = 0 := CharP.cast_eq_zero k₁ p
    have h2 : (p : O) = 0 := Subtype.ext (by simpa using h0)
    rw [← map_natCast (IsLocalRing.residue O) p, h2, map_zero]
  exact card_open_characters_le_pow hP p l n g hp hl hpl hK hch Sb hCb H hH

end G
end PadicSections
