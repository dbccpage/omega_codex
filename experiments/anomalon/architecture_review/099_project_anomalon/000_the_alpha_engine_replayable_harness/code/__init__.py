"""06_alpha_engine.code: Cohort 11 Bounded Operational Agency & Vertical Integration.

Provides:
- agency: Bounded operational agency, discrete viability envelopes, causal evaluation,
  licensing firewall, exact rational multicriteria selection.
- pipeline: Full 6-stage vertical pipeline (Substrate -> Observers -> Heyting -> Solvers -> TMS -> Agency),
  diagrammatic commutation audits, exact rational residuals, grand receipts.

AuthorityEffect: None.
Epistemic Posture: Claim Hygiene Compliant (bounded, narrow, receipt-grounded).
"""

from __future__ import annotations

import importlib.util
import sysconfig
from importlib import import_module
from typing import TYPE_CHECKING, Any
import sys
from pathlib import Path

# This package can shadow stdlib code on the harness's configured Python path.
# Load the real stdlib API without importing the optional research integration.
_stdlib_path = Path(sysconfig.get_path("stdlib")) / "code.py"
_spec = importlib.util.spec_from_file_location("_alpha_stdlib_code", _stdlib_path)
if _spec is None or _spec.loader is None:
    raise ImportError(f"Cannot load Python standard library code module: {_stdlib_path}")
_stdlib_code = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_stdlib_code)
InteractiveConsole = _stdlib_code.InteractiveConsole
InteractiveInterpreter = _stdlib_code.InteractiveInterpreter
interact = _stdlib_code.interact
compile_command = _stdlib_code.compile_command

if TYPE_CHECKING:
    from .agency import (
        AbilitySet,
        ActionAuthorizer,
        ActionEvalResult,
        ActionEvaluation,
        ActionProposal,
        AgencyReceipt,
        AgentController,
        AgentStepResult,
        BoundedMemory,
        CandidateAction,
        CausalEvaluator,
        CommutationResidual,
        License,
        LicensedDriver,
        MemoryRecord,
        MulticriteriaSelector,
        RefusalReason,
        RetainedActionClass,
        StableSubsystem,
        StepRefusalData,
        StepResult,
        UnlicensedActionError,
        UtilityVector,
        ViabilityEnvelope,
        add_instance_action,
        add_requirement_action,
        canonical_model_digest,
        compute_canon_key,
        remove_instance_action,
        toggle_rule_action,
    )
    from .pipeline import (
        PipelineConfig,
        PipelineResult,
        Stage1Result,
        Stage2Result,
        Stage3Result,
        Stage4Result,
        Stage5Result,
        Stage6Result,
        audit_codec_roundtrip_commutation,
        audit_commutation_residuals,
        audit_composite_pipeline_commutation,
        audit_readout_step_commutation,
        audit_refusal_state_preservation,
        audit_sheaf_descent_commutation,
        canonical_grand_receipt_digest,
        canonical_json_dumps,
        decode_relational_to_substrate,
        encode_substrate_to_relational,
        execute_stage_1_substrate,
        execute_stage_2_measurement,
        execute_stage_3_grounding,
        execute_stage_4_solver,
        execute_stage_5_reasoning,
        execute_stage_6_agency,
        run_commutation_audit,
        run_vertical_pipeline,
    )

_EXPORTS: dict[str, tuple[str, str]] = {
    "AbilitySet": (".agency", "AbilitySet"),
    "ActionAuthorizer": (".agency", "ActionAuthorizer"),
    "ActionEvalResult": (".agency", "ActionEvalResult"),
    "ActionEvaluation": (".agency", "ActionEvaluation"),
    "ActionProposal": (".agency", "ActionProposal"),
    "AgencyReceipt": (".agency", "AgencyReceipt"),
    "AgentController": (".agency", "AgentController"),
    "AgentStepResult": (".agency", "AgentStepResult"),
    "BoundedMemory": (".agency", "BoundedMemory"),
    "CandidateAction": (".agency", "CandidateAction"),
    "CausalEvaluator": (".agency", "CausalEvaluator"),
    "CommutationResidual": (".agency", "CommutationResidual"),
    "License": (".agency", "License"),
    "LicensedDriver": (".agency", "LicensedDriver"),
    "MemoryRecord": (".agency", "MemoryRecord"),
    "MulticriteriaSelector": (".agency", "MulticriteriaSelector"),
    "PipelineConfig": (".pipeline", "PipelineConfig"),
    "PipelineResult": (".pipeline", "PipelineResult"),
    "RefusalReason": (".agency", "RefusalReason"),
    "RetainedActionClass": (".agency", "RetainedActionClass"),
    "StableSubsystem": (".agency", "StableSubsystem"),
    "Stage1Result": (".pipeline", "Stage1Result"),
    "Stage2Result": (".pipeline", "Stage2Result"),
    "Stage3Result": (".pipeline", "Stage3Result"),
    "Stage4Result": (".pipeline", "Stage4Result"),
    "Stage5Result": (".pipeline", "Stage5Result"),
    "Stage6Result": (".pipeline", "Stage6Result"),
    "StepRefusalData": (".agency", "StepRefusalData"),
    "StepResult": (".agency", "StepResult"),
    "UnlicensedActionError": (".agency", "UnlicensedActionError"),
    "UtilityVector": (".agency", "UtilityVector"),
    "ViabilityEnvelope": (".agency", "ViabilityEnvelope"),
    "add_instance_action": (".agency", "add_instance_action"),
    "add_requirement_action": (".agency", "add_requirement_action"),
    "audit_codec_roundtrip_commutation": (".pipeline", "audit_codec_roundtrip_commutation"),
    "audit_commutation_residuals": (".pipeline", "audit_commutation_residuals"),
    "audit_composite_pipeline_commutation": (".pipeline", "audit_composite_pipeline_commutation"),
    "audit_readout_step_commutation": (".pipeline", "audit_readout_step_commutation"),
    "audit_refusal_state_preservation": (".pipeline", "audit_refusal_state_preservation"),
    "audit_sheaf_descent_commutation": (".pipeline", "audit_sheaf_descent_commutation"),
    "canonical_grand_receipt_digest": (".pipeline", "canonical_grand_receipt_digest"),
    "canonical_json_dumps": (".pipeline", "canonical_json_dumps"),
    "canonical_model_digest": (".agency", "canonical_model_digest"),
    "compute_canon_key": (".agency", "compute_canon_key"),
    "decode_relational_to_substrate": (".pipeline", "decode_relational_to_substrate"),
    "encode_substrate_to_relational": (".pipeline", "encode_substrate_to_relational"),
    "execute_stage_1_substrate": (".pipeline", "execute_stage_1_substrate"),
    "execute_stage_2_measurement": (".pipeline", "execute_stage_2_measurement"),
    "execute_stage_3_grounding": (".pipeline", "execute_stage_3_grounding"),
    "execute_stage_4_solver": (".pipeline", "execute_stage_4_solver"),
    "execute_stage_5_reasoning": (".pipeline", "execute_stage_5_reasoning"),
    "execute_stage_6_agency": (".pipeline", "execute_stage_6_agency"),
    "remove_instance_action": (".agency", "remove_instance_action"),
    "run_commutation_audit": (".pipeline", "run_commutation_audit"),
    "run_vertical_pipeline": (".pipeline", "run_vertical_pipeline"),
    "toggle_rule_action": (".agency", "toggle_rule_action"),
}

__all__ = [
    # Agency core
    "AbilitySet",
    "ActionAuthorizer",
    "ActionEvalResult",
    "ActionEvaluation",
    "ActionProposal",
    "AgencyReceipt",
    "AgentController",
    "AgentStepResult",
    "BoundedMemory",
    "CandidateAction",
    "CausalEvaluator",
    "CommutationResidual",
    "License",
    "LicensedDriver",
    "MemoryRecord",
    "MulticriteriaSelector",
    "RefusalReason",
    "RetainedActionClass",
    "StableSubsystem",
    "StepRefusalData",
    "StepResult",
    "UnlicensedActionError",
    "UtilityVector",
    "ViabilityEnvelope",
    "add_instance_action",
    "add_requirement_action",
    "canonical_model_digest",
    "compute_canon_key",
    "remove_instance_action",
    "toggle_rule_action",
    # Pipeline core
    "PipelineConfig",
    "PipelineResult",
    "Stage1Result",
    "Stage2Result",
    "Stage3Result",
    "Stage4Result",
    "Stage5Result",
    "Stage6Result",
    "audit_codec_roundtrip_commutation",
    "audit_commutation_residuals",
    "audit_composite_pipeline_commutation",
    "audit_readout_step_commutation",
    "audit_refusal_state_preservation",
    "audit_sheaf_descent_commutation",
    "canonical_grand_receipt_digest",
    "canonical_json_dumps",
    "decode_relational_to_substrate",
    "encode_substrate_to_relational",
    "execute_stage_1_substrate",
    "execute_stage_2_measurement",
    "execute_stage_3_grounding",
    "execute_stage_4_solver",
    "execute_stage_5_reasoning",
    "execute_stage_6_agency",
    "run_commutation_audit",
    "run_vertical_pipeline",
]


def __getattr__(name: str) -> Any:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module_name, attribute = _EXPORTS[name]
    value = getattr(import_module(module_name, __name__), attribute)
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
