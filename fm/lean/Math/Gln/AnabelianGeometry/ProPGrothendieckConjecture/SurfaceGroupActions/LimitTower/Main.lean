import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.SmoothCurveForm

namespace ProPGrothendieck.SurfaceActionLimitTower.C
theorem nrm_holds₂ : RelationMatrixOfFrame := nrm_of tower_gridRelationsBaseChange
theorem c_MC (h : ProPGrothendieck.NodalCurveReduction.ChowFormExists₂) : allTowerExample := mc_of h allTowerSecondProperty_holds allTowerFirstProperty_holds
theorem c_head : GridRelationsBaseChange ∧ EqualRelationsEqualOrbits ∧ ModelOverSubfieldOfRelations ∧ UltrapowerProperties ∧ RelationMatrixOfFrame ∧ GenericPointStatement₃ ∧ allTowerFirstProperty₂ ∧ limitTowerFirstIsomorphism ∧ allTowerPrimeProperty ∧ allUltraproductTowerBase ∧ allUltraproductTowerFirst ∧ allTowerFirstProperty ∧ limitTowerIsomorphism₂ ∧ limitTowerDescent ∧ allTowerAction ∧ allTowerFiniteness ∧ allTowerNodes ∧ allNodalCase ∧ limitTowerSmoothCase ∧ allTowerConclusion :=
  ⟨tower_gridRelationsBaseChange, orb_holds₂, model_over_subfield_of_relations, upw_holds, nrm_holds₂, gen_holds₂, allTowerFirstProperty_holds, limitTowerFirstIsomorphism_holds, tower_allTowerPrimeProperty, allUltraproductTowerBase_holds, allUltraproductTowerFirst_holds, allTowerLevelOne_holds, aISO_holds₂, c_towerDescent, allTowerAction_holds, allTowerFiniteness_holds, allTowerNodes_holds₂, c_nodalCase, limitTowerSmoothCase_holds, allTowerConclusion_holds⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
