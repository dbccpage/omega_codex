import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerAssembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantTrace.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.AbelRelation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CommutatorClass.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UniversalNorms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UniversalNorms.CofinalityAndRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PeriodMapRank.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
variable (p : ℕ) [Fact p.Prime]

theorem completeCurveLocalTheorem_TrA : ConstantTracePrimitives₂ p := Tr.constantTracePrimitives_holds p
theorem surfaceGroupEigensections_holds : SurfaceGroupEigensections p := EigensectionsModSubmodule.surfaceGroupEigensections_holds₂ p
theorem minorLogDerivIndependent_holds : MinorLogDerivIndependent p := EigensectionsModSubmodule.minorLogDerivIndependent_holds₂ p
theorem smallSubgroupCleanQuotientRankThree_holds : LevelTower.SmallSubgroupCleanQuotientRankGeThree p := UniversalNormsCuspSpan.smallSubgroupCleanQuotientRankThree_closedSurface p
theorem rankFormula_holds : TowerFormsPoints.RankFormula p := UniversalNormsCuspSpan.rankFormula_closedSurface p

variable {p} (h : ClassHypotheses p)
include h
theorem noUniversalUnramifiedNorm_holds₃ : NoUniversalUnramifiedNorm p := UniversalNormsCuspSpan.noUniversalUnramifiedNorm_of_hypotheses p h (weightZeroCycleConstantClass_holds p)
theorem levelChainCofinal_holds₂ : CofinalityStatement p := UniversalNormsCuspSpan.levelChainCofinal_of_hypotheses p h (noUniversalUnramifiedNorm_holds₃ h)
theorem levelEtaRankOne_holds₂ : LevelEtaRankOne p := R1.r1_R1 p h (noUniversalUnramifiedNorm_holds₃ h)
theorem completeCurveLocalTheorem_I : W80.I_Cut p := I.commutator_class_moved p h (noUniversalUnramifiedNorm_holds₃ h)
theorem everyPointVisible_holds : W80.EveryPointVisible p := top_Vis h (levelEtaRankOne_holds₂ h) (completeCurveLocalTheorem_I h)
theorem abelRelation_holds : AbelRelation p := AbelRelation₂.abel_relation_closed_surface_group p h
theorem abelRelationAnyGenus_holds : L1.AbelRelationAnyGenus p := abelRelationAnyGenus_of_abelRelation₂ h (levelEtaRankOne_holds₂ h) (abelRelation_holds h)
theorem chowFormAnyGenus_holds : L1.ChowFormAnyGenus p := chowFormAnyGenus_of_abelRelation₂ h (levelEtaRankOne_holds₂ h) (abelRelation_holds h)
theorem visibleClassFromTower_holds : TowerData₂.VisibleClassFromTower p := visibleClassFromTower_of_rankFormula h (levelChainCofinal_holds₂ h) (levelEtaRankOne_holds₂ h) (abelRelation_holds h) (smallSubgroupCleanQuotientRankThree_holds p) (rankFormula_holds p)
theorem cofinalClassesFromTowers_holds : CofinalClassesFromTowers p := tow_C h (smallSubgroupCleanQuotientRankThree_holds p) (levelEtaRankOne_holds₂ h) (everyPointVisible_holds h) (visibleClassFromTower_holds h)
theorem towerProperty_closedSurface : TowerProperty p := tow_T h (cofinalClassesFromTowers_holds h)
theorem completeCurveLocalTheorem_Pt : SectionGivesBlock p := Pt.point_statement_of_classHypotheses p h
theorem algebraicFormsSpan_holds : TowerFormsPoints.AlgebraicFormsSpan p := (top_C3 h (completeCurveLocalTheorem_Pt h)).1
theorem generatorsOpenStabiliser_holds : TowerFormsPoints.GeneratorsOpenStabiliser p := (top_C3 h (completeCurveLocalTheorem_Pt h)).2.1
theorem hyperplanePointGivesClass_holds : TowerFormsPoints.HyperplanePointGivesBlock p := (top_C3 h (completeCurveLocalTheorem_Pt h)).2.2

end AbsoluteGrothendieck.CompleteCurveLocalTheorem
