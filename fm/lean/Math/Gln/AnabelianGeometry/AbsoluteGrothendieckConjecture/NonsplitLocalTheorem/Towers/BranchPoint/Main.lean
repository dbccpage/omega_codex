import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.CuspClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.TowersAgree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.EnlargementLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.PlaceCaseReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.LimitPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.FormsNonvanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ConjugateZerosDistinct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.KernelChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.FullModulePullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ChainStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.NearCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.LeadingVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.LargerGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.PlaceCase

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
variable (p : ℕ) [Fact p.Prime]

theorem pointClassEigensectionValues_holds₂ (h : In p) : PointClassEigensectionValues p := LargerGroup₂.pointClassEigensectionValues_of_in₂ h
theorem pointFormValueAtZero_holds₂ (h : In p) : PointFormValueAtZero p := Ff.pointFormValueAtZero_of_in₂ h
theorem legendreCurveDensityTheorem_holds₂ (h : In p) : ThirdPartStatement p := Ff.legendreCurveDensityTheorem_of_placeCase₂ h fun _ _ T _ _ _ _ s _ _ _ _ => LargerGroup₂.tendsto_ept_zero_and_exists_valuation_lt₂ h T s
theorem ultrafilterTowerDatumConstant_holds₂ (h : In p) : UltrafilterTowerDatumConstant p := Eg.ultrafilterTowerDatumConstant_of_in₃ h
theorem limitClassHasPlaceCocycle_holds₂ (h : In p) : LimitClassHasPlaceCocycle p := Ls.limitClassHasPlaceCocycle_of_in₂ h
theorem weightOneFormsAlgebraicAtCusps_holds₂ (h : In p) : WeightOneFormsAlgebraicAtCusps p := Md.weightOneFormsAlgebraicAtCusps_of_in₂ h
theorem chainOpenNormalCofinal_holds₂ (h : In p) : ChainOpenNormalCofinal p := Md.chainOpenNormalCofinal_of_in₂ h
theorem totalMultiplicityOverClass_holds₂ (h : In p) : TotalMultiplicityOverClass p := Mu.mu_main p h
theorem vanishingCuspClass_holds₂ (h : In p) : VanishingCuspClass p := Eg.vanishingCuspClass_of_in₃ h
theorem w82_flatSystemExists (h : In p) : CuspKillingLatticeExists p := Md.cuspKillingLatticeExists_of_in₂ h
theorem depthZeroStepCuspValues_holds₂ (h : In p) : DepthZeroStepCuspValues p := Eg.depthZeroStepCuspValues_of_in₃ h
theorem levelGenusAndPoints_holds₃ (h : In p) : LevelStatement p := Eg.levelGenusAndPoints_of_in₃ h
theorem towerEnlargementToStabilizer_holds₂ (h : In p) : TowerEnlargementToStabilizer p := En.towerEnlargementToStabilizer_of_in₃ p h
theorem genusZeroGluingMarkedExtension_holds₃ (h : In p) : AuxiliaryStatement p := Ls.genusZeroGluingMarkedExtension_of_chain₂ h (chainOpenNormalCofinal_holds₂ p h)
theorem cuspidalStabilizerNormalizes_holds₃ (h : In p) : NormStatement p := LeadingVector₂.no_main h (Md.exists_forms_separating_cusp_groups h)
theorem cuspidalPlaceLimitOfZeros_holds₂ (h : In p) : CuspidalPlaceLimitOfZeros p := NearCusps.cuspidalPlaceLimitOfZeros_of_placeCocycle h (weightOneFormsAlgebraicAtCusps_holds₂ p h) (limitClassHasPlaceCocycle_holds₂ p h) (cuspidalStabilizerNormalizes_holds₃ p h)
theorem cuspidalPlaceFixedByCuspGroup_holds₂ (h : In p) : CuspidalPlaceFixedByCuspGroup p := En.cuspidalPlaceFixedByCuspGroup_of_limitOfZeros₃ h (cuspidalPlaceLimitOfZeros_holds₂ p h)
theorem classHasFormOfTowerZero_of_visibleClass (h : In p) (hc : VisibleClassFromTower p) : ClassHasFormOfTowerZero p :=
  CommonTower₃.classHasFormOfTowerZero_of_enlargement₂ h hc (pointFormValueAtZero_holds₂ p h) (ultrafilterTowerDatumConstant_holds₂ p h) (legendreCurveDensityTheorem_holds₂ p h) (towerEnlargementToStabilizer_holds₂ p h)
theorem placeOverCuspClass_of_visibleClass (h : In p) (hc : VisibleClassFromTower p) : PlaceOverCuspClass p :=
  CommonTower₃.gt_g2 h (classHasFormOfTowerZero_of_visibleClass p h hc) (pointFormValueAtZero_holds₂ p h) (ultrafilterTowerDatumConstant_holds₂ p h) (legendreCurveDensityTheorem_holds₂ p h) (pointClassEigensectionValues_holds₂ p h) (limitClassHasPlaceCocycle_holds₂ p h) (depthZeroStepCuspValues_holds₂ p h)
    (levelGenusAndPoints_holds₃ p h) (vanishingCuspClass_holds₂ p h)
theorem exhaustionAtOneLevel_holds₂ (h : In p) : ExhaustionAtOneLevel p :=
  G3.exhaustionAtOneLevel_of_cuspKillingLattice h (pointFormValueAtZero_holds₂ p h) (legendreCurveDensityTheorem_holds₂ p h) (pointClassEigensectionValues_holds₂ p h) (limitClassHasPlaceCocycle_holds₂ p h) (genusZeroGluingMarkedExtension_holds₃ p h) (weightOneFormsAlgebraicAtCusps_holds₂ p h) (chainOpenNormalCofinal_holds₂ p h)
    (totalMultiplicityOverClass_holds₂ p h) (vanishingCuspClass_holds₂ p h) (w82_flatSystemExists p h)
theorem picardReductionImplication_holds₆ : NonsplitBranchPointMainStatement p := fun h hc =>
  LargerGroup₂.towerHasBranchPoint_of_placeOverCuspClass h (chainOpenNormalCofinal_holds₂ p h) (placeOverCuspClass_of_visibleClass p h hc) (exhaustionAtOneLevel_holds₂ p h) (cuspidalPlaceFixedByCuspGroup_holds₂ p h)

end AbsoluteGrothendieck.CrossedProductExtension.W82
end
