import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.FreeAndGenerated
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.FrobeniusData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.ReducedTowerLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.FreeProLCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.GeneratorRank
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Main
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

theorem reducedTowerGroupFreeProl_holds : ReducedTowerGroupFreeProl := by
  intro K _ p l n a u hl hn ha hu
  have : Fact l.Prime := ⟨hl⟩
  have : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  have hCI := TowerPlaceInertiaTransport.rk_ci hu
  have hl0 : (l : ClosureResidueField u) ≠ 0 := TowerPlaceInertiaTransport.rk_l hl hu
  have hN : PtNorm (abar u a) := GenusZeroFrobeniusInstance.ptNorm_abar_of_good ha hu
  obtain ⟨-, d, b, hb⟩ := TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds (ClosureResidueField u) (RatFunc (ClosureResidueField u))
    (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)) inferInstance hCI
    RatFuncLinearPrimes.isFunField inferInstance inferInstance hl0
    (towerHypothesis_cuspPlaces_of_ptNorm hn (abar u a) hN) ⟨_, pointToPlace_mem_cusps (abar u a) ⟨0, by omega⟩⟩
  have hd : d = n - 1 := by
    have h1 := card_characters_of_freeProL hl hb
    have h2 := card_characters_deck_puncturedLine kummerCharactersOfPuncturedLine_holds (ClosureResidueField u) l hl0 n hn (abar u a) hN
    unfold CgD at h1 h2
    exact Nat.pow_right_injective hl.two_le (h1.symm.trans h2)
  subst hd
  exact ⟨b, hb⟩

end G
end PadicSections
