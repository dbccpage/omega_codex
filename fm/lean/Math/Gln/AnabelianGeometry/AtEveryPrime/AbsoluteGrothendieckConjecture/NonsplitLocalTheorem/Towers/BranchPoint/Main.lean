import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.TowersAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.Enlargement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.EnlargementLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.LimitPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.FormsNonvanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ConjugateZerosDistinct
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.KernelChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.FullModulePullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ChainStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.NearCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.LeadingVector
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.PlaceCase

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
variable (p : ℕ) [Fact p.Prime]

theorem pointClassEigensectionValues_holds₂_atEveryPrime (h : InAtEveryPrime p) : PointClassEigensectionValuesAtEveryPrime p := LargerGroup₂.pointClassEigensectionValues_of_in₂_atEveryPrime h

theorem pointFormValueAtZero_holds₂_atEveryPrime (h : InAtEveryPrime p) : PointFormValueAtZeroAtEveryPrime p := Ff.pointFormValueAtZero_of_in₂_atEveryPrime h

theorem legendreCurveDensityTheorem_holds₂_atEveryPrime (h : InAtEveryPrime p) : ThirdPartStatementAtEveryPrime p := Ff.legendreCurveDensityTheorem_of_placeCase₂_atEveryPrime h fun _ _ T _ _ _ _ s _ _ _ _ => LargerGroup₂.tendsto_ept_zero_and_exists_valuation_lt₂_atEveryPrime h T s

theorem ultrafilterTowerDatumConstant_holds₂_atEveryPrime (h : InAtEveryPrime p) : UltrafilterTowerDatumConstantAtEveryPrime p := Eg.ultrafilterTowerDatumConstant_of_in₃_atEveryPrime h

theorem limitClassHasPlaceCocycle_holds₂_atEveryPrime (h : InAtEveryPrime p) : LimitClassHasPlaceCocycleAtEveryPrime p := Ls.limitClassHasPlaceCocycle_of_in₂_atEveryPrime h

theorem weightOneFormsAlgebraicAtCusps_holds₂_atEveryPrime (h : InAtEveryPrime p) : WeightOneFormsAlgebraicAtCuspsAtEveryPrime p := Md.weightOneFormsAlgebraicAtCusps_of_in₂_atEveryPrime h

theorem chainOpenNormalCofinal_holds₂_atEveryPrime (h : InAtEveryPrime p) : ChainOpenNormalCofinalAtEveryPrime p := Md.chainOpenNormalCofinal_of_in₂_atEveryPrime h

theorem totalMultiplicityOverClass_holds₂_atEveryPrime (h : InAtEveryPrime p) : TotalMultiplicityOverClassAtEveryPrime p := Mu.mu_main_atEveryPrime p h

theorem vanishingCuspClass_holds₂_atEveryPrime (h : InAtEveryPrime p) : VanishingCuspClassAtEveryPrime p := Eg.vanishingCuspClass_of_in₃_atEveryPrime h

theorem w82_flatSystemExists_atEveryPrime (h : InAtEveryPrime p) : CuspKillingLatticeExistsAtEveryPrime p := Md.cuspKillingLatticeExists_of_in₂_atEveryPrime h

theorem depthZeroStepCuspValues_holds₂_atEveryPrime (h : InAtEveryPrime p) : DepthZeroStepCuspValuesAtEveryPrime p := Eg.depthZeroStepCuspValues_of_in₃_atEveryPrime h

theorem levelGenusAndPoints_holds₃_atEveryPrime (h : InAtEveryPrime p) : LevelStatementAtEveryPrime p := Eg.levelGenusAndPoints_of_in₃_atEveryPrime h

theorem towerEnlargementToStabilizer_holds₂_atEveryPrime (h : InAtEveryPrime p) : TowerEnlargementToStabilizerAtEveryPrime p := En.towerEnlargementToStabilizer_of_in₃_atEveryPrime p h

theorem genusZeroGluingMarkedExtension_holds₃_atEveryPrime (h : InAtEveryPrime p) : AuxiliaryStatementAtEveryPrime p := Ls.genusZeroGluingMarkedExtension_of_chain₂_atEveryPrime h (chainOpenNormalCofinal_holds₂_atEveryPrime p h)

theorem cuspidalStabilizerNormalizes_holds₃_atEveryPrime (h : InAtEveryPrime p) : NormStatementAtEveryPrime p := LeadingVector₂.no_main_atEveryPrime h (Md.exists_forms_separating_cusp_groups_atEveryPrime h)

theorem cuspidalPlaceLimitOfZeros_holds₂_atEveryPrime (h : InAtEveryPrime p) : CuspidalPlaceLimitOfZerosAtEveryPrime p := NearCusps.cuspidalPlaceLimitOfZeros_of_placeCocycle_atEveryPrime h (weightOneFormsAlgebraicAtCusps_holds₂_atEveryPrime p h) (limitClassHasPlaceCocycle_holds₂_atEveryPrime p h) (cuspidalStabilizerNormalizes_holds₃_atEveryPrime p h)

theorem cuspidalPlaceFixedByCuspGroup_holds₂_atEveryPrime (h : InAtEveryPrime p) : CuspidalPlaceFixedByCuspGroupAtEveryPrime p := En.cuspidalPlaceFixedByCuspGroup_of_limitOfZeros₃_atEveryPrime h (cuspidalPlaceLimitOfZeros_holds₂_atEveryPrime p h)

theorem classHasFormOfTowerZero_of_visibleClass_atEveryPrime (h : InAtEveryPrime p) (hc : VisibleClassFromTowerAtEveryPrime p) : ClassHasFormOfTowerZeroAtEveryPrime p :=
  CommonTower₃.classHasFormOfTowerZero_of_enlargement₂_atEveryPrime h hc (pointFormValueAtZero_holds₂_atEveryPrime p h) (ultrafilterTowerDatumConstant_holds₂_atEveryPrime p h) (legendreCurveDensityTheorem_holds₂_atEveryPrime p h) (towerEnlargementToStabilizer_holds₂_atEveryPrime p h)

theorem placeOverCuspClass_of_visibleClass_atEveryPrime (h : InAtEveryPrime p) (hc : VisibleClassFromTowerAtEveryPrime p) : PlaceOverCuspClassAtEveryPrime p :=
  CommonTower₃.gt_g2_atEveryPrime h (classHasFormOfTowerZero_of_visibleClass_atEveryPrime p h hc) (pointFormValueAtZero_holds₂_atEveryPrime p h) (ultrafilterTowerDatumConstant_holds₂_atEveryPrime p h) (legendreCurveDensityTheorem_holds₂_atEveryPrime p h) (pointClassEigensectionValues_holds₂_atEveryPrime p h) (limitClassHasPlaceCocycle_holds₂_atEveryPrime p h) (depthZeroStepCuspValues_holds₂_atEveryPrime p h)
    (levelGenusAndPoints_holds₃_atEveryPrime p h) (vanishingCuspClass_holds₂_atEveryPrime p h)

theorem exhaustionAtOneLevel_holds₂_atEveryPrime (h : InAtEveryPrime p) : ExhaustionAtOneLevelAtEveryPrime p :=
  G3.exhaustionAtOneLevel_of_cuspKillingLattice_atEveryPrime h (pointFormValueAtZero_holds₂_atEveryPrime p h) (legendreCurveDensityTheorem_holds₂_atEveryPrime p h) (pointClassEigensectionValues_holds₂_atEveryPrime p h) (limitClassHasPlaceCocycle_holds₂_atEveryPrime p h) (genusZeroGluingMarkedExtension_holds₃_atEveryPrime p h) (weightOneFormsAlgebraicAtCusps_holds₂_atEveryPrime p h) (chainOpenNormalCofinal_holds₂_atEveryPrime p h)
    (totalMultiplicityOverClass_holds₂_atEveryPrime p h) (vanishingCuspClass_holds₂_atEveryPrime p h) (w82_flatSystemExists_atEveryPrime p h)

theorem picardReductionImplication_holds₆_atEveryPrime : NonsplitBranchPointMainStatementAtEveryPrime p := fun h hc =>
  LargerGroup₂.towerHasBranchPoint_of_placeOverCuspClass_atEveryPrime h (chainOpenNormalCofinal_holds₂_atEveryPrime p h) (placeOverCuspClass_of_visibleClass_atEveryPrime p h hc) (exhaustionAtOneLevel_holds₂_atEveryPrime p h) (cuspidalPlaceFixedByCuspGroup_holds₂_atEveryPrime p h)

end AbsoluteGrothendieck.CrossedProductExtension.W82

end
