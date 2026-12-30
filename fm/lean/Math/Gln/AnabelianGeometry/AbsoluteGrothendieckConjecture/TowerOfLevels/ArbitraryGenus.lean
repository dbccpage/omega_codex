import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassFromTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Main

namespace AbsoluteGrothendieck.LevelTower
variable (p : ℕ) [Fact p.Prime]

theorem abelRelationAnyGenus_of_levelEtaRankOne (hR : L0.LevelEtaRankOne p) : L1.AbelRelationAnyGenus p := AbelConverse.abelRelationAnyGenus_of_levelEtaRankOne₂ (PointsSpecialisationsForms.w75_InC p) (PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds p) hR
theorem chowFormAnyGenus_of_levelEtaRankOne (hR : L0.LevelEtaRankOne p) : L1.ChowFormAnyGenus p := AbelConverse.chowFormAnyGenus_of_levelEtaRankOne₂ (PointsSpecialisationsForms.w75_InC p) (PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds p) hR
theorem visibleClassFromTower_of_in (hI : In p) : W82.VisibleClassFromTower p := ClassFromTower₆.visibleClassFromTower_holds₁₂ hI
theorem visibleClassFromTower_of_genusZeroTower (h : W77.In p) (h3 : SmallSubgroupCleanQuotientRankGeThree p) : W82.VisibleClassFromTower p :=
  visibleClassFromTower_of_in p { h with ab := abelRelationAnyGenus_of_levelEtaRankOne p h.r1, chow := chowFormAnyGenus_of_levelEtaRankOne p h.r1, n3 := h3 }

end AbsoluteGrothendieck.LevelTower
