import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.CuspClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.TowerAgreement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.EnlargementLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.PlaceCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ZeroLimitConclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.FormNonvanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ConjugateZeroClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.KernelChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.FullModulePullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.KernelChainStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.NearbyClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.LeadingVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.LargerGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.CoordinateLimit

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82
variable (p : ℕ) [Fact p.Prime]

theorem pointClassEigensectionValues_holds (h : In p) : PointClassEigensectionValues p := LargerGroup.pointClassEigensectionValues_of_in h
theorem pointFormValueAtZero_holds (h : In p) : PointFormValueAtZero p := Ff.pointFormValueAtZero_of_in h
theorem legendreCurveDensityTheorem_holds (h : In p) : ThirdPartStatement p := Ff.legendreCurveDensityTheorem_of_placeCase h fun _ _ T _ _ _ _ s _ _ _ _ => LargerGroup.tendsto_ept_zero_and_exists_valuation_lt h T s
theorem ultrafilterTowerDatumConstant_holds (h : In p) : UltrafilterTowerDatumConstant p := Eg.ultrafilterTowerDatumConstant_of_in h
theorem limitClassHasPlaceCocycle_holds (h : In p) : LimitClassHasPlaceCocycle p := Ls.limitClassHasPlaceCocycle_of_in h
theorem weightOneFormsAlgebraicAtCusps_holds (h : In p) : WeightOneFormsAlgebraicAtCusps p := Md.weightOneFormsAlgebraicAtCusps_of_in h
theorem chainOpenNormalCofinal_holds (h : In p) : ChainOpenNormalCofinal p := Md.chainOpenNormalCofinal_of_in h
theorem totalMultiplicityOverClass_holds (h : In p) : TotalMultiplicityOverClass p := Mu.mu_main p h
theorem vanishingCuspClass_holds (h : In p) : VanishingCuspClass p := Eg.vanishingCuspClass_of_in h
theorem w82_flatSystemExists (h : In p) : CuspKillingLatticeExists p := Md.cuspKillingLatticeExists_of_in h
theorem depthZeroStepCuspValues_holds (h : In p) : DepthZeroStepCuspValues p := Eg.depthZeroStepCuspValues_of_in h
theorem levelGenusAndPoints_holds₂ (h : In p) : LevelStatement p := Eg.levelGenusAndPoints_of_in h
theorem towerEnlargementToStabilizer_holds (h : In p) : TowerEnlargementToStabilizer p := En.towerEnlargementToStabilizer_of_in p h
theorem genusZeroGluingMarkedExtension_holds₂ (h : In p) : AuxiliaryStatement p := Ls.genusZeroGluingMarkedExtension_of_chain h (chainOpenNormalCofinal_holds p h)
theorem cuspidalStabilizerNormalizes_holds₂ (h : In p) : NormStatement p := LeadingVector.no_main h (Md.exists_forms_separating_cusps h)
theorem cuspidalPlaceLimitOfZeros_holds (h : In p) : CuspidalPlaceLimitOfZeros p := NearbyClasses.cuspidalPlaceLimitOfZeros_of_normalizes h (weightOneFormsAlgebraicAtCusps_holds p h) (limitClassHasPlaceCocycle_holds p h) (cuspidalStabilizerNormalizes_holds₂ p h)
theorem cuspidalPlaceFixedByCuspGroup_holds (h : In p) : CuspidalPlaceFixedByCuspGroup p := En.cuspidalPlaceFixedByCuspGroup_of_limitOfZeros h (cuspidalPlaceLimitOfZeros_holds p h)
theorem classHasFormOfTowerZero_of_visibleClassFromTower (h : In p) (hc : VisibleClassFromTower p) : ClassHasFormOfTowerZero p :=
  CommonTower.classHasFormOfTowerZero_of_enlargement h hc (pointFormValueAtZero_holds p h) (ultrafilterTowerDatumConstant_holds p h) (legendreCurveDensityTheorem_holds p h) (towerEnlargementToStabilizer_holds p h)
theorem placeOverCuspClass_of_visibleClassFromTower (h : In p) (hc : VisibleClassFromTower p) : PlaceOverCuspClass p :=
  CommonTower.gt_g2 h (classHasFormOfTowerZero_of_visibleClassFromTower p h hc) (pointFormValueAtZero_holds p h) (ultrafilterTowerDatumConstant_holds p h) (legendreCurveDensityTheorem_holds p h) (pointClassEigensectionValues_holds p h) (limitClassHasPlaceCocycle_holds p h) (depthZeroStepCuspValues_holds p h)
    (levelGenusAndPoints_holds₂ p h) (vanishingCuspClass_holds p h)
theorem exhaustionAtOneLevel_holds (h : In p) : ExhaustionAtOneLevel p :=
  G3.exhaustionAtOneLevel_of_cuspKillingLatticeExists h (pointFormValueAtZero_holds p h) (legendreCurveDensityTheorem_holds p h) (pointClassEigensectionValues_holds p h) (limitClassHasPlaceCocycle_holds p h) (genusZeroGluingMarkedExtension_holds₂ p h) (weightOneFormsAlgebraicAtCusps_holds p h) (chainOpenNormalCofinal_holds p h)
    (totalMultiplicityOverClass_holds p h) (vanishingCuspClass_holds p h) (w82_flatSystemExists p h)
theorem picardReductionImplication_holds₅ : GaussPointClassStatement p := fun h hc =>
  LargerGroup.towerHasBranchPoint_of_exhaustionAtOneLevel h (chainOpenNormalCofinal_holds p h) (placeOverCuspClass_of_visibleClassFromTower p h hc) (exhaustionAtOneLevel_holds p h) (cuspidalPlaceFixedByCuspGroup_holds p h)

end AbsoluteGrothendieck.WeakMarkings.U.W82
end
