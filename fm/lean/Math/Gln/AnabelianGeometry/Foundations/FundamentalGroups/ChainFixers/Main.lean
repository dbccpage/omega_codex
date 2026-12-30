import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.FixedField
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.KummerGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.KummerCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Galois
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.FreeRank

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR

theorem chainMemTower_of (hCi : NormalisedChainInTower) : ChainMemTower := by
  intro k _ p l n a hy z S hz
  obtain ⟨hk, hp, hcp, -, hl, hpl, hn, ha⟩ := hy
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  exact (hCi k l n a hk hl hl0 hn ha z S hz).fst

theorem chainFixerCharacterSpan_of_U (hCi : NormalisedChainInTower) (hU : RootMultiplicityDivisibleOffBranchSet) : ChainFixerCharacterSpan :=
  chainFixerCharacterSpan_of (chainFixerCharacterIsKummer_of_b (chainFixerCharacterKummerPrimePow_of existsKummerGeneratorModPrimePow_holds
    (fixedPowerFactorisationPrimePow_of (chainFixedElementIsRational_of hCi) hU hCi))) hCi

theorem towerLeChainFieldNormalised_of_leaves (hG : FreeOpenSubgroupsMeet) (hCi : NormalisedChainInTower) (hFz : ChainFixerFreeProL) (hU : RootMultiplicityDivisibleOffBranchSet) :
    TowerLeChainFieldNormalised :=
  towerLeChainFieldNormalised_of hG (chainMemTower_of hCi) deckIsProL_holds hFz (chainFixerCharacterSpan_of_U hCi hU) towerEqOfFixerTrivial_holds

theorem towerLeChainFieldNormalised_of_freeOpen_rootMult (hG : FreeOpenSubgroupsMeet) (hU : RootMultiplicityDivisibleOffBranchSet) : TowerLeChainFieldNormalised :=
  towerLeChainFieldNormalised_of_leaves hG normalisedChainInTower_holds chainFixerFreeProL_holds hU

end G
end PadicSections
