import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ArbitraryGenus
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassFromTower.Main

namespace AbsoluteGrothendieck.LevelTower
variable (p : ℕ) [Fact p.Prime]

theorem abelRelationAnyGenus_of_levelEtaRankOne_atEveryPrime (hR : L0.LevelEtaRankOneAtEveryPrime p) : L1.AbelRelationAnyGenusAtEveryPrime p := AbelConverse.abelRelationAnyGenus_of_levelEtaRankOne₂_atEveryPrime (PointsSpecialisationsForms.w75_InC_atEveryPrime p) (PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds_atEveryPrime p) hR

theorem chowFormAnyGenus_of_levelEtaRankOne_atEveryPrime (hR : L0.LevelEtaRankOneAtEveryPrime p) : L1.ChowFormAnyGenusAtEveryPrime p := AbelConverse.chowFormAnyGenus_of_levelEtaRankOne₂_atEveryPrime (PointsSpecialisationsForms.w75_InC_atEveryPrime p) (PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds_atEveryPrime p) hR

theorem visibleClassFromTower_of_in_atEveryPrime (hI : InAtEveryPrime p) : W82.VisibleClassFromTowerAtEveryPrime p := ClassFromTower₆.visibleClassFromTower_holds₁₂_atEveryPrime hI

theorem visibleClassFromTower_of_genusZeroTower_atEveryPrime (h : W77.InAtEveryPrime p) (h3 : SmallSubgroupCleanQuotientRankGeThreeAtEveryPrime p) : W82.VisibleClassFromTowerAtEveryPrime p :=
  visibleClassFromTower_of_in_atEveryPrime p { h with ab := abelRelationAnyGenus_of_levelEtaRankOne_atEveryPrime p h.r1, chow := chowFormAnyGenus_of_levelEtaRankOne_atEveryPrime p h.r1, n3 := h3 }

end AbsoluteGrothendieck.LevelTower
