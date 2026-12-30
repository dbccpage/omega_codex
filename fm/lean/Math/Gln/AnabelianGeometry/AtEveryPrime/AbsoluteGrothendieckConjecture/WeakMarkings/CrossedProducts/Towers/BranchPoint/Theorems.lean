import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.TowerAgreement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.EnlargementCoordinate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.EnlargementLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ZeroLimitConclusion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.FormNonvanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ConjugateZeroClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.KernelChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.FullModulePullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.KernelChainStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.NearbyClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.LeadingVector
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.CoordinateLimit

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82
variable (p : ℕ) [Fact p.Prime]

theorem pointClassEigensectionValues_holds_atEveryPrime (h : InAtEveryPrime p) : PointClassEigensectionValuesAtEveryPrime p := LargerGroup.pointClassEigensectionValues_of_in_atEveryPrime h

theorem pointFormValueAtZero_holds_atEveryPrime (h : InAtEveryPrime p) : PointFormValueAtZeroAtEveryPrime p := Ff.pointFormValueAtZero_of_in_atEveryPrime h

theorem legendreCurveDensityTheorem_holds_atEveryPrime (h : InAtEveryPrime p) : ThirdPartStatementAtEveryPrime p := Ff.legendreCurveDensityTheorem_of_placeCase_atEveryPrime h fun _ _ T _ _ _ _ s _ _ _ _ => LargerGroup.tendsto_ept_zero_and_exists_valuation_lt_atEveryPrime h T s

theorem ultrafilterTowerDatumConstant_holds_atEveryPrime (h : InAtEveryPrime p) : UltrafilterTowerDatumConstantAtEveryPrime p := Eg.ultrafilterTowerDatumConstant_of_in_atEveryPrime h

theorem limitClassHasPlaceCocycle_holds_atEveryPrime (h : InAtEveryPrime p) : LimitClassHasPlaceCocycleAtEveryPrime p := Ls.limitClassHasPlaceCocycle_of_in_atEveryPrime h

theorem weightOneFormsAlgebraicAtCusps_holds_atEveryPrime (h : InAtEveryPrime p) : WeightOneFormsAlgebraicAtCuspsAtEveryPrime p := Md.weightOneFormsAlgebraicAtCusps_of_in_atEveryPrime h

theorem chainOpenNormalCofinal_holds_atEveryPrime (h : InAtEveryPrime p) : ChainOpenNormalCofinalAtEveryPrime p := Md.chainOpenNormalCofinal_of_in_atEveryPrime h

theorem totalMultiplicityOverClass_holds_atEveryPrime (h : InAtEveryPrime p) : TotalMultiplicityOverClassAtEveryPrime p := Mu.mu_main_atEveryPrime p h

theorem vanishingCuspClass_holds_atEveryPrime (h : InAtEveryPrime p) : VanishingCuspClassAtEveryPrime p := Eg.vanishingCuspClass_of_in_atEveryPrime h

theorem w82_flatSystemExists_atEveryPrime (h : InAtEveryPrime p) : CuspKillingLatticeExistsAtEveryPrime p := Md.cuspKillingLatticeExists_of_in_atEveryPrime h

theorem depthZeroStepCuspValues_holds_atEveryPrime (h : InAtEveryPrime p) : DepthZeroStepCuspValuesAtEveryPrime p := Eg.depthZeroStepCuspValues_of_in_atEveryPrime h

theorem levelGenusAndPoints_holds₂_atEveryPrime (h : InAtEveryPrime p) : LevelStatementAtEveryPrime p := Eg.levelGenusAndPoints_of_in_atEveryPrime h

theorem towerEnlargementToStabilizer_holds_atEveryPrime (h : InAtEveryPrime p) : TowerEnlargementToStabilizerAtEveryPrime p := En.towerEnlargementToStabilizer_of_in_atEveryPrime p h

theorem genusZeroGluingMarkedExtension_holds₂_atEveryPrime (h : InAtEveryPrime p) : AuxiliaryStatementAtEveryPrime p := Ls.genusZeroGluingMarkedExtension_of_chain_atEveryPrime h (chainOpenNormalCofinal_holds_atEveryPrime p h)

theorem cuspidalStabilizerNormalizes_holds₂_atEveryPrime (h : InAtEveryPrime p) : NormStatementAtEveryPrime p := LeadingVector.no_main_atEveryPrime h (Md.exists_forms_separating_cusps_atEveryPrime h)

theorem cuspidalPlaceLimitOfZeros_holds_atEveryPrime (h : InAtEveryPrime p) : CuspidalPlaceLimitOfZerosAtEveryPrime p := NearbyClasses.cuspidalPlaceLimitOfZeros_of_normalizes_atEveryPrime h (weightOneFormsAlgebraicAtCusps_holds_atEveryPrime p h) (limitClassHasPlaceCocycle_holds_atEveryPrime p h) (cuspidalStabilizerNormalizes_holds₂_atEveryPrime p h)

theorem cuspidalPlaceFixedByCuspGroup_holds_atEveryPrime (h : InAtEveryPrime p) : CuspidalPlaceFixedByCuspGroupAtEveryPrime p := En.cuspidalPlaceFixedByCuspGroup_of_limitOfZeros_atEveryPrime h (cuspidalPlaceLimitOfZeros_holds_atEveryPrime p h)

theorem classHasFormOfTowerZero_of_visibleClassFromTower_atEveryPrime (h : InAtEveryPrime p) (hc : VisibleClassFromTowerAtEveryPrime p) : ClassHasFormOfTowerZeroAtEveryPrime p :=
  CommonTower.classHasFormOfTowerZero_of_enlargement_atEveryPrime h hc (pointFormValueAtZero_holds_atEveryPrime p h) (ultrafilterTowerDatumConstant_holds_atEveryPrime p h) (legendreCurveDensityTheorem_holds_atEveryPrime p h) (towerEnlargementToStabilizer_holds_atEveryPrime p h)

theorem placeOverCuspClass_of_visibleClassFromTower_atEveryPrime (h : InAtEveryPrime p) (hc : VisibleClassFromTowerAtEveryPrime p) : PlaceOverCuspClassAtEveryPrime p :=
  CommonTower.gt_g2_atEveryPrime h (classHasFormOfTowerZero_of_visibleClassFromTower_atEveryPrime p h hc) (pointFormValueAtZero_holds_atEveryPrime p h) (ultrafilterTowerDatumConstant_holds_atEveryPrime p h) (legendreCurveDensityTheorem_holds_atEveryPrime p h) (pointClassEigensectionValues_holds_atEveryPrime p h) (limitClassHasPlaceCocycle_holds_atEveryPrime p h) (depthZeroStepCuspValues_holds_atEveryPrime p h)
    (levelGenusAndPoints_holds₂_atEveryPrime p h) (vanishingCuspClass_holds_atEveryPrime p h)

theorem exhaustionAtOneLevel_holds_atEveryPrime (h : InAtEveryPrime p) : ExhaustionAtOneLevelAtEveryPrime p :=
  G3.exhaustionAtOneLevel_of_cuspKillingLatticeExists_atEveryPrime h (pointFormValueAtZero_holds_atEveryPrime p h) (legendreCurveDensityTheorem_holds_atEveryPrime p h) (pointClassEigensectionValues_holds_atEveryPrime p h) (limitClassHasPlaceCocycle_holds_atEveryPrime p h) (genusZeroGluingMarkedExtension_holds₂_atEveryPrime p h) (weightOneFormsAlgebraicAtCusps_holds_atEveryPrime p h) (chainOpenNormalCofinal_holds_atEveryPrime p h)
    (totalMultiplicityOverClass_holds_atEveryPrime p h) (vanishingCuspClass_holds_atEveryPrime p h) (w82_flatSystemExists_atEveryPrime p h)

theorem picardReductionImplication_holds₅_atEveryPrime : GaussPointClassStatementAtEveryPrime p := fun h hc =>
  LargerGroup.towerHasBranchPoint_of_exhaustionAtOneLevel_atEveryPrime h (chainOpenNormalCofinal_holds_atEveryPrime p h) (placeOverCuspClass_of_visibleClassFromTower_atEveryPrime p h hc) (exhaustionAtOneLevel_holds_atEveryPrime p h) (cuspidalPlaceFixedByCuspGroup_holds_atEveryPrime p h)

end AbsoluteGrothendieck.WeakMarkings.U.W82

end
