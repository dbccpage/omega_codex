import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.KeyLemma
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Injectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.SpanningForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.TowerAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.NaturalityAndCount
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TowerClasses.SurfaceGroupTowers

namespace ProPGrothendieck
theorem inQ : PadicConstantsStatements := padicConstantsStatements_of_form_statements fun p _ =>
  have o := AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.closedSurfaceTowers_Om1 p
  ⟨key_main p, formsSpan_of_differentialOfCharacter o (inj_main p), cnt_of o (inj_main p), nat_of o, tow_main⟩
theorem localSurfaceQuotientCriterion_holds₂ : LocalSurfaceQuotientCriterion := (cm_head inQ).1.1
theorem main_IS : SurfaceQuotientSubPadicCase := (cm_head inQ).1.2.1
theorem proPHomConjectureForCurves_holds₂ : ProPHomConjectureForCurves := (cm_head inQ).1.2.2.1
theorem subPadicExtensionIsCurveGroup_holds : SubPadicExtensionIsCurveGroup := (cm_head inQ).1.2.2.2
theorem main_members : SurfaceQuotientExamples ∧ SubPadicHypothesesMetProperly ∧ ThreePuncturedLineNonabelianQuotient ∧ SurfaceQuotientPadicExample ∧ DoubleCoverNumberFieldExample ∧ GroupExtensionExample ∧ FullTowerLevelsExample := (cm_head inQ).2
theorem main_leaves : allQuotientTowerExists ∧ allOpenSubgroupTowerLevels ∧ allEquivariantEmbeddingUnique ∧ aTS ∧ allCurveGroupTowerProperty ∧ allUniqueTowerMorphism ∧ allCurveTowerCofinalLevels :=
  ⟨allQuotientTowerExists_holds, allOpenSubgroupTowerLevels_holds, allEquivariantEmbeddingUnique_holds inQ, all_subPadic_tower_has_solution inQ inH, cm_TH inQ inH, allUniqueTowerMorphism_holds inQ inH, allCurveTowerCofinalLevels_holds⟩
theorem Main : LocalSurfaceQuotientCriterion ∧ SurfaceQuotientSubPadicCase ∧ ProPHomConjectureForCurves ∧ SubPadicExtensionIsCurveGroup ∧ SurfaceQuotientExamples := ⟨localSurfaceQuotientCriterion_holds₂, main_IS, proPHomConjectureForCurves_holds₂, subPadicExtensionIsCurveGroup_holds, cm_IM⟩
end ProPGrothendieck
