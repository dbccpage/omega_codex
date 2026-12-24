"""Rabbit Prompt Intake Stack & Diagnostic Packet Pipeline.

Proves that raw natural-language prompts like 'Rabbit' travel through local intake without semantic laundering:
1. test_rabbit_source_loci_cover_claimed_witness_strings: exact source spans verified against RABBIT_PROMPT.
2. test_rabbit_residual_fingerprints_are_content_addressed: content-addressed SHA256 fingerprints derived from family_id|artifact_hash|span|observer|zero_rel|diff_id.
3. test_rabbit_symbolic_descent_requires_real_loss_ledger: D step requires a structured LossLedger with unresolved losses.
4. test_rabbit_lambda_requires_lce_and_prime001_transport_receipt: Λ lift requires LCE gates passed & Prime 001 transport receipt.
5. test_rabbit_cochain_lowering_refused_without_certificate: Cochain lowering refused without CochainLoweringCertificate.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple

try:
    from omega_prompt_packets import (
        CarrierKind,
        PromptPacketCore,
        sha256_text,
    )
except ImportError:
    CarrierKind = None
    PromptPacketCore = None

    def sha256_text(t: str) -> str:
        return hashlib.sha256(t.encode("utf-8")).hexdigest()


from omega_engines.prompt_intake_engine import (
    normalize_text,
    perceive,
)
from omega_engines.prompt_diagnosis_engine import (
    PromptDiagnosisEngine,
)
from .dda import DdaTraceEngine
from .lce import LceEngine, ContextExtensionRequest
from .round9 import (
    DiagnosticFamily,
    SourceLocus,
    DiagnosticResidualPacket,
    validate_diagnostic_packet,
    compute_content_addressed_fingerprint,
    LossLedger,
    LossEntry,
)
from .types import DdaLetter

RABBIT_PROMPT = (
    "How many rabbits will exist a time t=10 if we evaluate a simple rabbit growth differential equation "
    "as a functino of time t and we will use 10 as days or we can just pretend t is unit less."
)


def _compute_hash(text: str) -> str:
    return "sha256:" + hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


@dataclass
class CochainLoweringCertificate:
    carrier_id: str
    has_declared_d0: bool
    has_declared_d1: bool
    cochain_square_zero_witness: bool  # d1 d0 = 0

    @property
    def is_certified(self) -> bool:
        return (
            self.has_declared_d0
            and self.has_declared_d1
            and self.cochain_square_zero_witness
        )


@dataclass
class Prime001TransportReceipt:
    receipt_id: str
    source_carrier: str
    target_carrier: str
    residual_preservation_verified: bool
    authority_effect: str = "None"


@dataclass
class IntakeTraceEntry:
    candidate_id: str
    family_id: str
    source_locus: Optional[SourceLocus]
    intake_adapter_status: (
        str  # "ADMITTED", "REFUSED_UNGROUNDED_LOCUS", "REFUSED_UNREGISTERED_FAMILY"
    )
    enters_dda_trace: bool
    refusal_reason: Optional[str] = None


@dataclass
class IntakeTrace:
    entries: List[IntakeTraceEntry] = field(default_factory=list)

    def process_candidate(
        self,
        candidate_dict: Dict[str, Any],
        dda_engine: Optional[DdaTraceEngine] = None,
    ) -> IntakeTraceEntry:
        """Process pre-admission candidate. Only admitted candidates enter DdaTrace."""
        candidate_id = str(candidate_dict.get("candidate_id", "cand_001"))
        family_id = str(candidate_dict.get("family_id", "UnknownFamily"))
        locus_raw = candidate_dict.get("source_locus")

        # Check grounding & family registration BEFORE DDA admission
        if (
            not locus_raw
            or not isinstance(locus_raw, dict)
            or not locus_raw.get("artifact_hash")
        ):
            entry = IntakeTraceEntry(
                candidate_id=candidate_id,
                family_id=family_id,
                source_locus=None,
                intake_adapter_status="REFUSED_UNGROUNDED_LOCUS",
                enters_dda_trace=False,
                refusal_reason="Pre-admission refusal: source_locus ungrounded or null",
            )
            self.entries.append(entry)
            return entry

        valid_families = {f.value for f in DiagnosticFamily}
        if family_id not in valid_families:
            entry = IntakeTraceEntry(
                candidate_id=candidate_id,
                family_id=family_id,
                source_locus=None,
                intake_adapter_status="REFUSED_UNREGISTERED_FAMILY",
                enters_dda_trace=False,
                refusal_reason=f"Pre-admission refusal: family_id '{family_id}' not in closed registry",
            )
            self.entries.append(entry)
            return entry

        # Valid candidate passes intake gate
        locus = SourceLocus(
            artifact_hash=locus_raw["artifact_hash"],
            span_start=int(locus_raw.get("span_start", 0)),
            span_end=int(locus_raw.get("span_end", 0)),
            source_text_hash=locus_raw["source_text_hash"],
        )
        entry = IntakeTraceEntry(
            candidate_id=candidate_id,
            family_id=family_id,
            source_locus=locus,
            intake_adapter_status="ADMITTED",
            enters_dda_trace=True,
        )
        self.entries.append(entry)
        return entry


class RabbitIntakePipeline:
    """Pipeline processing the raw Rabbit prompt through intake and DDA trace lowering."""

    def __init__(self, prompt: str = RABBIT_PROMPT):
        self.prompt = prompt
        self.normalized_prompt = normalize_text(prompt)
        self.prompt_hash = _compute_hash(prompt)
        self.artifact_hash = "sha256:rabbit_prompt_v1"
        self.blake3_hash = sha256_text(prompt)
        self.prompt_geometry = perceive(prompt)
        self.prompt_packet = PromptPacketCore.from_raw(
            prompt, kind=CarrierKind.USER_PROMPT
        )

        self.diagnosis_engine = PromptDiagnosisEngine()
        self.intake_trace = IntakeTrace()

    def build_diagnostic_packet_bundle(self) -> List[DiagnosticResidualPacket]:
        """Construct the 6 typed diagnostic residual packets with content-addressed fingerprints."""
        # 1. GrammarRepairPacket (span 28..113 covers "a time" and "functino")
        grammar_span = (28, 113)
        grammar_fp = compute_content_addressed_fingerprint(
            family_id=DiagnosticFamily.GrammarRepairPacket.value,
            artifact_hash=self.artifact_hash,
            span_start=grammar_span[0],
            span_end=grammar_span[1],
            observer_id="grammar_parser",
            zero_rel_id="grammatical_equivalence_under_declared_language",
            diff_id="diff_grammar_001",
        )
        grammar_dict = {
            "family_id": DiagnosticFamily.GrammarRepairPacket.value,
            "family_version": "v1",
            "source_locus": {
                "artifact_hash": self.artifact_hash,
                "span_start": grammar_span[0],
                "span_end": grammar_span[1],
                "source_text_hash": self.prompt_hash,
            },
            "carrier": {"carrier_id": "RawTextSpan"},
            "observer": {"observer_id": "grammar_parser"},
            "primitive_difference": {"diff_id": "diff_grammar_001"},
            "zero_rel": {
                "zero_rel_id": "grammatical_equivalence_under_declared_language"
            },
            "witness_or_refusal": {
                "repairs": [
                    {"observed": "a time", "proposed": "at time"},
                    {"observed": "functino", "proposed": "function"},
                ]
            },
            "residual_fingerprint": grammar_fp,
            "support_grade": "DiagnosticOnly",
            "authority_effect": "None",
        }

        # 2. ModelSelectionResidual (span 57..99 covers "simple rabbit growth differential equation")
        model_span = (57, 99)
        model_fp = compute_content_addressed_fingerprint(
            family_id=DiagnosticFamily.ModelSelectionResidual.value,
            artifact_hash=self.artifact_hash,
            span_start=model_span[0],
            span_end=model_span[1],
            observer_id="model_family_slot_checker",
            zero_rel_id="same_declared_model_family",
            diff_id="diff_model_sel_001",
        )
        model_sel_dict = {
            "family_id": DiagnosticFamily.ModelSelectionResidual.value,
            "family_version": "v1",
            "source_locus": {
                "artifact_hash": self.artifact_hash,
                "span_start": model_span[0],
                "span_end": model_span[1],
                "source_text_hash": self.prompt_hash,
            },
            "carrier": {"carrier_id": "SemanticFrame"},
            "observer": {"observer_id": "model_family_slot_checker"},
            "primitive_difference": {"diff_id": "diff_model_sel_001"},
            "zero_rel": {"zero_rel_id": "same_declared_model_family"},
            "witness_or_refusal": {
                "source_phrase": "simple rabbit growth differential equation",
                "candidate_models": [
                    "exponential",
                    "logistic",
                    "constant_rate",
                    "stochastic_birth_death",
                ],
                "selected_default": None,
                "refusal_route": "MODEL_UNDERDECLARED",
            },
            "residual_fingerprint": model_fp,
            "support_grade": "DiagnosticOnly",
            "authority_effect": "None",
        }

        # 3. UnitGaugePacket (span 140..188 covers "10 as days" and "unit less")
        unit_span = (140, 188)
        unit_fp = compute_content_addressed_fingerprint(
            family_id=DiagnosticFamily.UnitGaugePacket.value,
            artifact_hash=self.artifact_hash,
            span_start=unit_span[0],
            span_end=unit_span[1],
            observer_id="unit_policy_checker",
            zero_rel_id="same_unit_policy",
            diff_id="diff_unit_001",
        )

        unit_dict = {
            "family_id": DiagnosticFamily.UnitGaugePacket.value,
            "family_version": "v1",
            "source_locus": {
                "artifact_hash": self.artifact_hash,
                "span_start": unit_span[0],
                "span_end": unit_span[1],
                "source_text_hash": self.prompt_hash,
            },
            "carrier": {"carrier_id": "UnitGaugePacket"},
            "observer": {"observer_id": "unit_policy_checker"},
            "primitive_difference": {"diff_id": "diff_unit_001"},
            "zero_rel": {"zero_rel_id": "same_unit_policy"},
            "witness_or_refusal": {
                "variable": "t",
                "value": 10,
                "unit_options": ["days", "unitless"],
                "selected": "unresolved",
                "required_consistency": [
                    "if t is days, r has units day^-1",
                    "if t is unitless, equation is nondimensionalized",
                ],
                "refusal_route": "UNIT_POLICY_AMBIGUOUS",
            },
            "residual_fingerprint": unit_fp,
            "support_grade": "DiagnosticOnly",
            "authority_effect": "None",
        }

        # 4. OutputTypeResidual (span 0..17 covers "How many rabbits")
        output_span = (0, 17)
        output_fp = compute_content_addressed_fingerprint(
            family_id=DiagnosticFamily.OutputTypeResidual.value,
            artifact_hash=self.artifact_hash,
            span_start=output_span[0],
            span_end=output_span[1],
            observer_id="output_type_checker",
            zero_rel_id="same_output_interpretation_policy",
            diff_id="diff_output_001",
        )
        output_dict = {
            "family_id": DiagnosticFamily.OutputTypeResidual.value,
            "family_version": "v1",
            "source_locus": {
                "artifact_hash": self.artifact_hash,
                "span_start": output_span[0],
                "span_end": output_span[1],
                "source_text_hash": self.prompt_hash,
            },
            "carrier": {"carrier_id": "OutputTypeResidual"},
            "observer": {"observer_id": "output_type_checker"},
            "primitive_difference": {"diff_id": "diff_output_001"},
            "zero_rel": {"zero_rel_id": "same_output_interpretation_policy"},
            "witness_or_refusal": {
                "requested_output": "number of rabbits",
                "model_output_type": "real_valued_population_estimate",
                "unresolved_policy": [
                    "report real estimate",
                    "round",
                    "floor",
                    "stochastic integer model",
                ],
                "refusal_route": "OUTPUT_TYPE_UNRESOLVED",
            },
            "residual_fingerprint": output_fp,
            "support_grade": "DiagnosticOnly",
            "authority_effect": "None",
        }

        # 5. ParameterCompletenessResidual (span 0..187 covers full prompt)
        param_span = (0, len(self.prompt))
        param_fp = compute_content_addressed_fingerprint(
            family_id=DiagnosticFamily.ParameterCompletenessResidual.value,
            artifact_hash=self.artifact_hash,
            span_start=param_span[0],
            span_end=param_span[1],
            observer_id="ode_parameter_completeness_checker",
            zero_rel_id="same_complete_model_spec",
            diff_id="diff_param_001",
        )
        param_dict = {
            "family_id": DiagnosticFamily.ParameterCompletenessResidual.value,
            "family_version": "v1",
            "source_locus": {
                "artifact_hash": self.artifact_hash,
                "span_start": param_span[0],
                "span_end": param_span[1],
                "source_text_hash": self.prompt_hash,
            },
            "carrier": {"carrier_id": "ParameterCompletenessResidual"},
            "observer": {"observer_id": "ode_parameter_completeness_checker"},
            "primitive_difference": {"diff_id": "diff_param_001"},
            "zero_rel": {"zero_rel_id": "same_complete_model_spec"},
            "witness_or_refusal": {
                "required_slots": [
                    "equation",
                    "initial_condition",
                    "growth_rate",
                    "target_time",
                ],
                "supplied_slots": ["target_time"],
                "missing_slots": ["equation", "initial_condition", "growth_rate"],
                "refusal_route": "MISSING_MODEL_PARAMETERS",
            },
            "residual_fingerprint": param_fp,
            "support_grade": "DiagnosticOnly",
            "authority_effect": "None",
        }

        # 6. TaskIntentPacket (span 0..57 covers task request)
        task_span = (0, 57)
        task_fp = compute_content_addressed_fingerprint(
            family_id=DiagnosticFamily.TaskIntentPacket.value,
            artifact_hash=self.artifact_hash,
            span_start=task_span[0],
            span_end=task_span[1],
            observer_id="task_intent_slot_checker",
            zero_rel_id="same_task_contract",
            diff_id="diff_task_001",
        )
        task_dict = {
            "family_id": DiagnosticFamily.TaskIntentPacket.value,
            "family_version": "v1",
            "source_locus": {
                "artifact_hash": self.artifact_hash,
                "span_start": task_span[0],
                "span_end": task_span[1],
                "source_text_hash": self.prompt_hash,
            },
            "carrier": {"carrier_id": "TaskIntentPacket"},
            "observer": {"observer_id": "task_intent_slot_checker"},
            "primitive_difference": {"diff_id": "diff_task_001"},
            "zero_rel": {"zero_rel_id": "same_task_contract"},
            "witness_or_refusal": {
                "requested_action": "compute",
                "output_expectation": "numeric_answer",
                "refusal_route": "TASK_CONTRACT_AMBIGUOUS",
            },
            "residual_fingerprint": task_fp,
            "support_grade": "DiagnosticOnly",
            "authority_effect": "None",
        }

        raw_dicts = [
            grammar_dict,
            model_sel_dict,
            unit_dict,
            output_dict,
            param_dict,
            task_dict,
        ]

        validated_packets = []
        for d in raw_dicts:
            pkt = validate_diagnostic_packet(d, verify_fingerprint=True)
            validated_packets.append(pkt)

        return validated_packets

    def execute_admitted_dda_trace(
        self,
        include_symbolic_carrier: bool = False,
        loss_ledger: Optional[LossLedger] = None,
        lce_licensed: bool = True,
        prime001_receipt: Optional[Prime001TransportReceipt] = None,
    ) -> Tuple[DdaTraceEngine, str]:
        """Execute DDA trace steps for the admitted Rabbit intake."""
        engine = DdaTraceEngine("DDA_RABBIT_PROMPT")

        # 1. C: Context exposure
        engine.emit_step(
            DdaLetter.C,
            "S0_raw_prompt",
            "S1_context_exposed",
            "RabbitPrompt",
            "NotComputed",
            "NotComputed",
            "W_intake_001",
        )

        # 2. E: Exact repair ("functino" -> "function")
        engine.emit_step(
            DdaLetter.E,
            "S1_context_exposed",
            "S2_typo_repaired",
            "RabbitPrompt",
            "NotComputed",
            "ExactClass",
            "W_repair_functino",
        )

        # 3. E: Exact repair ("a time" -> "at time")
        engine.emit_step(
            DdaLetter.E,
            "S2_typo_repaired",
            "S3_grammar_repaired",
            "RabbitPrompt",
            "ExactClass",
            "ExactClass",
            "W_repair_atime",
        )

        # 4. C: Slot extraction
        engine.emit_step(
            DdaLetter.C,
            "S3_grammar_repaired",
            "S4_slots_extracted",
            "RabbitPrompt",
            "ExactClass",
            "NotComputed",
            "W_slots_001",
        )

        # 5. R: Residual projection
        engine.emit_step(
            DdaLetter.R,
            "S4_slots_extracted",
            "S5_residuals_projected",
            "RabbitPrompt",
            "NotComputed",
            "ClosedResidual",
            "W_residuals_bundle",
            refusal_reason="MODEL_UNDERDECLARED: UNIT_POLICY_AMBIGUOUS: MISSING_MODEL_PARAMETERS",
        )

        if include_symbolic_carrier:
            # GATED LIFT CHECK: Λ requires LCE gates passed & Prime 001 transport receipt
            lce_req = ContextExtensionRequest(
                request_id="req_symbolic_ode",
                current_context_id="RabbitPrompt",
                open_residual_ref="fp_model_selection_rabbit",
                q1_residual_ref=None,
                proposed_extension_tokens=["SymbolicOdeCarrier"],
                attempted_same_level_operations=["numeric_evaluation_attempt_at_t=10"],
            )
            lce_engine = LceEngine()
            lic_ext = lce_engine.evaluate_request(lce_req)

            if (
                not lce_licensed
                or not lic_ext.all_gates_passed
                or not prime001_receipt
                or not prime001_receipt.residual_preservation_verified
            ):
                # Refuse unlicensed lift -> M · T
                engine.emit_step(
                    DdaLetter.M,
                    "S5_residuals_projected",
                    "S_refused_lift",
                    "RabbitPrompt",
                    "ClosedResidual",
                    "ClosedResidual",
                    "W_refuse_unlicensed_lift",
                    refusal_reason="UNLICENSED_LIFT_REFUSED",
                )
                engine.emit_step(
                    DdaLetter.T,
                    "S_refused_lift",
                    "TERMINAL_WITH_DEBT",
                    "RabbitPrompt",
                    "ClosedResidual",
                    "ClosedResidual",
                    "W_terminal_absorption",
                )
                return engine, engine.get_tape_string()

            # 6. Λ: Structural lift to SymbolicOdeCarrier
            engine.emit_step(
                DdaLetter.LAMBDA,
                "S5_residuals_projected",
                "S6_symbolic_carrier_lifted",
                "SymbolicOdeCarrier",
                "ClosedResidual",
                "ClosedResidual",
                "W_lift_symbolic_ode",
            )

            # GATED DESCENT CHECK: D requires structured LossLedger with unresolved losses
            required_unresolved_losses = {
                "numeric_answer_uncomputed",
                "model_family_underdeclared",
                "initial_condition_r0_missing",
                "growth_rate_r_missing",
                "unit_policy_unresolved",
                "output_type_unresolved",
            }
            ledger_loss_ids = (
                {
                    e.loss_id
                    for e in loss_ledger.entries.values()
                    if e.discharge_status == "unresolved"
                }
                if loss_ledger
                else set()
            )

            if not loss_ledger or not required_unresolved_losses.issubset(
                ledger_loss_ids
            ):
                # Refuse descent without structured LossLedger -> M · T
                engine.emit_step(
                    DdaLetter.M,
                    "S6_symbolic_carrier_lifted",
                    "S_refused_descent",
                    "SymbolicOdeCarrier",
                    "ClosedResidual",
                    "ClosedResidual",
                    "W_refuse_descent_without_loss_ledger",
                    refusal_reason="DESCENT_WITHOUT_LOSS_LEDGER_REFUSED",
                )
                engine.emit_step(
                    DdaLetter.T,
                    "S_refused_descent",
                    "TERMINAL_WITH_DEBT",
                    "SymbolicOdeCarrier",
                    "ClosedResidual",
                    "ClosedResidual",
                    "W_terminal_absorption",
                )
                return engine, engine.get_tape_string()

            # 7. D: Descent with loss ledger
            engine.emit_step(
                DdaLetter.D,
                "S6_symbolic_carrier_lifted",
                "S7_symbolic_descent",
                "SymbolicOdeCarrier",
                "ClosedResidual",
                "ClosedResidual",
                "W_loss_ledger_numeric_to_symbolic",
            )
            # 8. I: Receipt integration
            engine.emit_step(
                DdaLetter.I,
                "S7_symbolic_descent",
                "S8_integrated",
                "SymbolicOdeCarrier",
                "ClosedResidual",
                "ClosedResidual",
                "W_integrate_receipts",
            )
            # 9. T: Terminalization with debt
            engine.emit_step(
                DdaLetter.T,
                "S8_integrated",
                "TERMINAL_WITH_DEBT",
                "SymbolicOdeCarrier",
                "ClosedResidual",
                "ClosedResidual",
                "W_terminal_absorption",
            )
        else:
            # 6. I: Receipt integration
            engine.emit_step(
                DdaLetter.I,
                "S5_residuals_projected",
                "S6_integrated",
                "RabbitPrompt",
                "ClosedResidual",
                "ClosedResidual",
                "W_integrate_receipts",
            )
            # 7. T: Terminalization with debt
            engine.emit_step(
                DdaLetter.T,
                "S6_integrated",
                "TERMINAL_WITH_DEBT",
                "RabbitPrompt",
                "ClosedResidual",
                "ClosedResidual",
                "W_terminal_absorption",
            )

        return engine, engine.get_tape_string()


def validate_silent_model_selection(model_selection_dict: Dict[str, Any]) -> None:
    """Validate that model selection does not silently select exponential growth."""
    selected_default = model_selection_dict.get("selected_default")
    selection_basis = model_selection_dict.get("selection_basis")

    if selected_default == "exponential" and selection_basis == "silently_inferred":
        raise ValueError(
            "Model selection non-laundering failure: silent selection of 'exponential' model is refused under MODEL_UNDERDECLARED"
        )

    if model_selection_dict.get(
        "selected_default"
    ) is not None and not model_selection_dict.get("explicit_user_assumption"):
        raise ValueError(
            "Model selection non-laundering failure: selected_default must be None unless explicitly marked as a user assumption"
        )


def create_rabbit_diagnostic_packets(
    prompt: str = RABBIT_PROMPT,
) -> List[DiagnosticResidualPacket]:
    pipeline = RabbitIntakePipeline(prompt)
    return pipeline.build_diagnostic_packet_bundle()


def build_rabbit_intake_trace(prompt: str = RABBIT_PROMPT) -> IntakeTrace:
    pipeline = RabbitIntakePipeline(prompt)
    pkts = pipeline.build_diagnostic_packet_bundle()
    for pkt in pkts:
        locus_dict = {
            "artifact_hash": pkt.source_locus.artifact_hash,
            "span_start": pkt.source_locus.span_start,
            "span_end": pkt.source_locus.span_end,
            "source_text_hash": pkt.source_locus.source_text_hash,
        }
        pipeline.intake_trace.process_candidate(
            {
                "candidate_id": f"cand_{pkt.family_id}",
                "family_id": pkt.family_id,
                "source_locus": locus_dict,
            }
        )
    return pipeline.intake_trace


def run_rabbit_dda_subtrace(
    engine: Optional[DdaTraceEngine] = None,
    include_symbolic_carrier: bool = False,
    lce_licensed: bool = True,
    prime001_receipt: Optional[Prime001TransportReceipt] = None,
    loss_ledger: Optional[LossLedger] = None,
) -> Tuple[DdaTraceEngine, str]:
    pipeline = RabbitIntakePipeline(RABBIT_PROMPT)
    if engine is not None:
        pipeline.dda_engine = engine
    return pipeline.execute_admitted_dda_trace(
        include_symbolic_carrier=include_symbolic_carrier,
        loss_ledger=loss_ledger,
        lce_licensed=lce_licensed,
        prime001_receipt=prime001_receipt,
    )


def build_rabbit_loss_ledger() -> LossLedger:
    ledger = LossLedger()
    losses = [
        ("numeric_answer_uncomputed", "C0_to_C1", "numeric_answer"),
        ("model_family_underdeclared", "C1_to_C2", "model_family"),
        ("initial_condition_r0_missing", "C2_to_C3", "r0"),
        ("growth_rate_r_missing", "C3_to_C4", "r"),
        ("unit_policy_unresolved", "C4_to_C5", "unit_policy"),
        ("output_type_unresolved", "C5_to_C6", "output_type"),
    ]
    for lid, src, orig in losses:
        ledger.add_entry(
            LossEntry(
                loss_id=lid,
                source_anchor=src,
                original_carrier=orig,
                current_carrier_status="active",
                discharge_status="unresolved",
                authority_effect="None",
            )
        )
    return ledger
