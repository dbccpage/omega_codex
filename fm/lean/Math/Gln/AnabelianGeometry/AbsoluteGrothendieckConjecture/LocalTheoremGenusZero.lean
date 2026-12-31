import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.NoPersistentClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Reductions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Results
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Main

namespace AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem l0_parts : Parts p where
  nc := ConstantClassPlane.noConstantClassOfStep_holds p
  tr := TransportRankOne.transportPreservesMultiplicity_of p
  pair := TransportRankOne.transportsAndPairsExist_of p
  cof := TransportRankOne.levelChainCofinal_of p
  r1 := TransportRankOne.levelEtaRankOne_of p
  ab := PointsSpecialisationsForms.abelRelationGenusZero_of_gaussFieldCocycle p
  chow := PointsSpecialisationsForms.chowFormGenusZero_of_gaussFieldCocycle p
  x2 := PointsSpecialisationsForms.etaComponentsExtensionBound_of_gaussFieldCocycle p
  hi := PointsSpecialisationsForms.etaComponentsGrowthBound_of_gaussFieldCocycle p
  ch := PointsSpecialisationsForms.chowFormExistence_holds p
  hw := CrossedProductTowers.genusZeroCuspWeightNorm₂ p
  pl := CrossedProductTowers.pencilGaussBound_of_chowFormExists p
  link := CrossedProductTowers.chowFormSupportEq₂ p
  pts := CrossedProductTowers.chowFormHyperplanePoints₂ p
  dim := CrossedProductTowers.chowFormSupportDimLeOne₂ p
  gen := CrossedProductTowers.generation_holds p
  cpt := CrossedProductTowers.boundedFamilyUltralimitExists₂ p
  lim := CrossedProductTowers.limitSetNonemptyStable p
  gal := CrossedProductTowers.galoisTheory_holds p
  om := CrossedProductTowers.differentialOfCharacter₂ p
  lam := CrossedProductTowers.gaussPointLambdaExists₂ p
  cap := CrossedProductTowers.quotientByCuspInertia₂ p
  bas := CrossedProductTowers.placeValuesAndClasses p
  pnt := CrossedProductTowers.point_properties_hold p
  cuspCondition₂ := CrossedProductTowers.cusp_properties_hold p
  conj := CrossedProductTowers.conjugation_holds p
  e83 := CrossedProductTowers.existsFullTower₂ p
  e91 := CrossedProductTowers.cofinalFunctionField₂ p
  e92 := CrossedProductTowers.towerGenusZero₂ p
  red := CrossedProductTowers.tateAlgebraReduction p
  tow := W77.visibleFormCombinationOfTowerForms_holds
  perf := TowerFormsPoints.perfectnessStatement_holds₃ p
  rank := TowerFormsPoints.rankFormula_holds₂ p
  tw := TowerFormsPoints.twistedConjugationAction_holds₆ p
  finL := TowerFormsPoints.finiteSetInFiniteExtension_holds p
  top := TowerFormsPoints.picardReductionImplication_holds₃ p

theorem l0_main : GenusZeroLocalTheoremSplit p := (l0_parts p).genusZeroLocalTheoremSplit_holds

end AbsoluteGrothendieck.L0

#print AbsoluteGrothendieck.L0.GenusZeroLocalTheoremSplit
#print AbsoluteGrothendieck.L0.IsLine1
