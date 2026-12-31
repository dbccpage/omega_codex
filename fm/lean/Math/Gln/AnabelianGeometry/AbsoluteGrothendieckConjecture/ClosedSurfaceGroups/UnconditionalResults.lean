import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Results
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois
variable (p : ℕ) [Fact p.Prime]

theorem classHypotheses_holds : ClassHypotheses p :=
  ⟨closedSurface_existence p, closedSurface_classesOfPoint p, cuspStatement_holds₂ p, closedSurface_kernelClassesInvariant p, closedSurface_stepsExist p, closedSurface_stepProperties p, familyContainsLevel_holds₂ p, closedSurface_transportPreservesMultiplicity p, closedSurface_transportsAndPairsExist p,
    closedSurface_etaComponentsGrowthBound p, Up.up_Ex p, Up.markedGroups_classesOfPoint p⟩
theorem noUniversalUnramifiedNorm_holds : NoUniversalUnramifiedNorm p := noUniversalUnramifiedNorm_holds₃ (classHypotheses_holds p)
theorem levelChainCofinal_holds₃ : CofinalityStatement p := levelChainCofinal_holds₂ (classHypotheses_holds p)
theorem levelEtaRankOne_holds₃ : LevelEtaRankOne p := levelEtaRankOne_holds₂ (classHypotheses_holds p)
theorem closedSurface_visibility_holds : W80.I_Cut p := completeCurveLocalTheorem_I (classHypotheses_holds p)
theorem everyPointVisible_holds₂ : W80.EveryPointVisible p := everyPointVisible_holds (classHypotheses_holds p)
theorem abelRelation_holds₂ : AbelRelation p := abelRelation_holds (classHypotheses_holds p)
theorem abelRelationAnyGenus_holds₂ : L1.AbelRelationAnyGenus p := abelRelationAnyGenus_holds (classHypotheses_holds p)
theorem chowFormAnyGenus_holds₂ : L1.ChowFormAnyGenus p := chowFormAnyGenus_holds (classHypotheses_holds p)
theorem visibleClassFromTower_holds₂ : TowerData₂.VisibleClassFromTower p := visibleClassFromTower_holds (classHypotheses_holds p)
theorem cofinalClassesFromTowers_holds₂ : CofinalClassesFromTowers p := cofinalClassesFromTowers_holds (classHypotheses_holds p)
theorem towerProperty_holds : TowerProperty p := towerProperty_closedSurface (classHypotheses_holds p)
theorem closed_surface_point_statement_holds : SectionGivesBlock p := completeCurveLocalTheorem_Pt (classHypotheses_holds p)
theorem algebraicFormsSpan_holds₂ : TowerFormsPoints.AlgebraicFormsSpan p := algebraicFormsSpan_holds (classHypotheses_holds p)
theorem generatorsOpenStabiliser_holds₂ : TowerFormsPoints.GeneratorsOpenStabiliser p := generatorsOpenStabiliser_holds (classHypotheses_holds p)
theorem closedSurface_hyperplanePointGivesBlock_holds : TowerFormsPoints.HyperplanePointGivesBlock p := hyperplanePointGivesClass_holds (classHypotheses_holds p)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem
