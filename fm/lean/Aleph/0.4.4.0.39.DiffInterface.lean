import Aleph.«0.0.2.3.2.DiffInterface»

/-!
# Aleph.«0.4.4.0.39.DiffInterface»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/DiffInterface.lean`.
Each declaration below has the same signature in `Aleph.«0.0.2.3.2.DiffInterface»`.
That declaration carries both sources. This module does not redeclare it and does not add a property.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.

* `structure DiffInterface.DiffObs`
* `def DiffInterface.ZeroRel`
* `theorem DiffInterface.zeroRel_equivalence`
* `def DiffInterface.kernelObs`
* `theorem DiffInterface.kernel_zeroRel`
* `def DiffInterface.obsSetoid`
* `def DiffInterface.ObsQuotient`
* `def DiffInterface.ObsQuotient.mk`
* `theorem DiffInterface.obsQuotient_eq_of_zero`
* `structure DiffInterface.Stage`
* `def DiffInterface.ActiveObstruction`
* `def DiffInterface.Stage.withObs`
* `theorem DiffInterface.no_guard_no_obstruction`
* `theorem DiffInterface.unretained_not_active`
* `theorem DiffInterface.distinguished_not_active`
* `structure DiffInterface.BareReflection`
* `theorem DiffInterface.bare_reflection_certifies_active_obstruction`
* `def DiffInterface.Refines`
* `theorem DiffInterface.refines_preserves_distinctions`
* `structure DiffInterface.StageMaps`
* `def DiffInterface.MapSaturated`
* `structure DiffInterface.ClosureStep`
* `def DiffInterface.ClosureStep.apply`
* `theorem DiffInterface.closure_preserves_old_distinctions`
* `theorem DiffInterface.closure_kills_demanded`
* `theorem DiffInterface.closure_adds_no_obstruction`
* `inductive DiffInterface.RequestKind`
* `structure DiffInterface.ExtensionProposal`
* `inductive DiffInterface.ClosureOutcome`
* `inductive DiffInterface.RunResult`
* `def DiffInterface.drive`
* `theorem DiffInterface.drive_terminates`
* `def DiffInterface.cview`
* `def DiffInterface.mkStage`
* `theorem DiffInterface.cview_distinct_mono`
* `theorem DiffInterface.tower_closed`
* `def DiffInterface.towerReflection`
* `theorem DiffInterface.tower_obstruction`
* `def DiffInterface.swapTop`
* `theorem DiffInterface.swapTop_view`
* `theorem DiffInterface.swapTop_live_inj`
* `def DiffInterface.towerMaps`
* `def DiffInterface.towerDemand`
* `def DiffInterface.towerClosure`
* `theorem DiffInterface.tower_step_composes`
* `theorem DiffInterface.tower_successor_step`
* `def DiffInterface.activePairs`
* `theorem DiffInterface.mem_activePairs`
* `def DiffInterface.measureC`
* `theorem DiffInterface.mem_activePairs_iff_active`
* `theorem DiffInterface.closed_measure_zero`
* `theorem DiffInterface.preclose_measure_pos`
* `def DiffInterface.towerDemandList`
* `theorem DiffInterface.tower_demand_characterized`
* `theorem DiffInterface.tower_demand_bound`
* `def DiffInterface.towerNext`
* `theorem DiffInterface.towerNext_decrease`
* `theorem DiffInterface.tower_fuel_terminates`
* `theorem DiffInterface.bool_view_pigeonhole`
* `def DiffInterface.bStage`
* `theorem DiffInterface.bool_grammar_obstruction`
* `theorem DiffInterface.no_bool_view_is_closed`
* `def DiffInterface.boolProposal`
* `def DiffInterface.freshUnguarded`
* `theorem DiffInterface.cm_freshness`
* `def DiffInterface.tagView`
* `def DiffInterface.tagStage`
* `theorem DiffInterface.cm_tagging`
* `def DiffInterface.edgeView`
* `def DiffInterface.edgeStage`
* `theorem DiffInterface.cm_edge`
* `def DiffInterface.hashStage`
* `theorem DiffInterface.cm_hash`
* `def DiffInterface.tokenOf`
* `def DiffInterface.repetitionStage`
* `theorem DiffInterface.cm_repetition`
-/

