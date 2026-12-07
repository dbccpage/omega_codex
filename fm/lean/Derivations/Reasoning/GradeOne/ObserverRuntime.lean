import OperationTreeFold
import RuntimeLimits
import SLevel
import Sweeper

namespace Reasoning.GradeOne.ObserverRuntime

-- OWE-4379
theorem internal_operation_tree_effect_closure_laws :
    (type_of% @_root_.PaperER007.internal_operation_tree_effect_closure) ∧
    (type_of% @_root_.PaperER007.internal_operation_tree_outputs_not_authority) :=
  ⟨@_root_.PaperER007.internal_operation_tree_effect_closure,
   @_root_.PaperER007.internal_operation_tree_outputs_not_authority⟩

-- OWE-4380
theorem diagnostic_rank_suggestion_non_authority_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.diagnostic_rank_suggestion_non_authority) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.calibrated_refusal_not_autoimmune_exceeded) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.zero_false_refusal_budget_forces_zero_false_refusals) :=
  ⟨@_root_.SnSymbolGameAndPackets.diagnostic_rank_suggestion_non_authority,
   @_root_.SnSymbolGameAndPackets.calibrated_refusal_not_autoimmune_exceeded,
   @_root_.SnSymbolGameAndPackets.zero_false_refusal_budget_forces_zero_false_refusals⟩

-- OWE-4381
theorem same_level_target_not_licensed_lift_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.same_level_target_not_licensed_lift) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.no_budget_drop_blocks_licensed_lift) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.trigger_alone_does_not_license_same_level_lift) :=
  ⟨@_root_.SnSymbolGameAndPackets.same_level_target_not_licensed_lift,
   @_root_.SnSymbolGameAndPackets.no_budget_drop_blocks_licensed_lift,
   @_root_.SnSymbolGameAndPackets.trigger_alone_does_not_license_same_level_lift⟩

-- OWE-4382
theorem redacted_prompt_memory_is_public_safe_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.redacted_prompt_memory_is_public_safe) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.raw_prompt_blocks_public_memory) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.missing_hash_blocks_public_memory) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.append_public_memory_event_increments_count) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.append_safe_prompt_memory_preserves_raw_free) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.append_redacted_prompt_memory_preserves_raw_free) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.append_raw_prompt_memory_raw_count_positive) :=
  ⟨@_root_.SnSymbolGameAndPackets.redacted_prompt_memory_is_public_safe,
   @_root_.SnSymbolGameAndPackets.raw_prompt_blocks_public_memory,
   @_root_.SnSymbolGameAndPackets.missing_hash_blocks_public_memory,
   @_root_.SnSymbolGameAndPackets.append_public_memory_event_increments_count,
   @_root_.SnSymbolGameAndPackets.append_safe_prompt_memory_preserves_raw_free,
   @_root_.SnSymbolGameAndPackets.append_redacted_prompt_memory_preserves_raw_free,
   @_root_.SnSymbolGameAndPackets.append_raw_prompt_memory_raw_count_positive⟩

-- OWE-4383
theorem packet_shape_forgets_semantic_truth :
    (type_of% @_root_.SnSymbolGameAndPackets.packet_shape_forgets_semantic_truth) :=
  @_root_.SnSymbolGameAndPackets.packet_shape_forgets_semantic_truth

-- OWE-4384
theorem licensed_lift_not_silent_on_declared_structure_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.licensed_lift_not_silent_on_declared_structure) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.licensed_lift_forces_next_level) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.licensed_lift_consumes_budget) :=
  ⟨@_root_.SnSymbolGameAndPackets.licensed_lift_not_silent_on_declared_structure,
   @_root_.SnSymbolGameAndPackets.licensed_lift_forces_next_level,
   @_root_.SnSymbolGameAndPackets.licensed_lift_consumes_budget⟩

-- OWE-4390
theorem operation_output_not_authority_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.operation_output_not_authority) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.operation_tree_output_not_authority) :=
  ⟨@_root_.SnSymbolGameAndPackets.operation_output_not_authority,
   @_root_.SnSymbolGameAndPackets.operation_tree_output_not_authority⟩

-- OWE-4391
theorem certificate_requires_all_gates_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.certificate_requires_all_gates) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.no_certificate_without_witness) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.no_certificate_without_author_blind_gate) :=
  ⟨@_root_.SnSymbolGameAndPackets.certificate_requires_all_gates,
   @_root_.SnSymbolGameAndPackets.no_certificate_without_witness,
   @_root_.SnSymbolGameAndPackets.no_certificate_without_author_blind_gate⟩

-- OWE-4392
theorem append_survived_monotone_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.append_survived_monotone) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.append_killed_monotone) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.append_obligation_monotone) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.append_survived_preserves_killed) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.append_killed_preserves_obligations) :=
  ⟨@_root_.SnSymbolGameAndPackets.append_survived_monotone,
   @_root_.SnSymbolGameAndPackets.append_killed_monotone,
   @_root_.SnSymbolGameAndPackets.append_obligation_monotone,
   @_root_.SnSymbolGameAndPackets.append_survived_preserves_killed,
   @_root_.SnSymbolGameAndPackets.append_killed_preserves_obligations⟩

-- The non-updated counters are definitionally preserved on every lane.
theorem sweep_other_counters (s : SnSymbolGameAndPackets.SweepLedger) :
    (SnSymbolGameAndPackets.appendSurvived s).killed = s.killed ∧
    (SnSymbolGameAndPackets.appendSurvived s).obligations = s.obligations ∧
    (SnSymbolGameAndPackets.appendKilled s).survived = s.survived ∧
    (SnSymbolGameAndPackets.appendKilled s).obligations = s.obligations ∧
    (SnSymbolGameAndPackets.appendObligation s).survived = s.survived ∧
    (SnSymbolGameAndPackets.appendObligation s).killed = s.killed :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Reasoning.GradeOne.ObserverRuntime
