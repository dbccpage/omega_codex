"""Pydantic v2 contracts for the Rust files of ``omega_epistemic_immune_system``.

One model and one entry per Rust source file, keyed by module name in
``CONTRACTS``. This file is the only copy of the contract data in this folder.
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

from pydantic import BaseModel, ConfigDict

CRATE = "omega_epistemic_immune_system"


class RustFileContract(BaseModel):
    model_config = ConfigDict(extra="allow", populate_by_name=True)

    schema_version: str = "omega.contract.v1"
    contract_id: str
    title: str | None = None
    kind: str | None = "rust_file_contract"
    status: str | None = "active"
    layer: str | int | None = None
    crate: str | None = CRATE
    module: str | None = None
    file: str | None = None
    rust_binding: dict[str, Any] | None = None
    symbols: list[str] | None = None
    owns: list[str] | None = None
    relationships: dict[str, Any] | None = None


def _contract(
    module: str, title: str, symbols: list[str], owns: list[str]
) -> RustFileContract:
    file = f"crates_rs/{CRATE}/src/{module}.rs"
    return RustFileContract(
        contract_id=f"urn:omega:rust:{CRATE}:{module}:v1.0.0",
        title=title,
        module=module,
        file=file,
        rust_binding={"crate": CRATE, "module": module, "file": file},
        symbols=symbols,
        owns=owns,
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        does_not_own=["authority_promotion", "unscoped_claims"],
    )


CONTRACTS: dict[str, RustFileContract] = {
    contract.module: contract
    for contract in (
        _contract(
            "activation",
            (
                "Receipt-bound learned-guard activation; no admission or execution path.  This "
                "profile extends the legacy regex gate w..."
            ),
            [
                "DetectorHitInput",
                "DetectorHitRefV1",
                "new",
                "hit_id",
                "spec_id",
                "failure_code",
                "subject_id",
                "DangerSignalInput",
                "DangerSignalReceiptV1",
                "receipt_id",
                "observer_id",
                "evidence_digest",
                "GuardActivationInput",
                "GuardActivationReceiptV1",
                "disposition",
                "independence_basis",
                "evaluate_activation",
            ],
            [
                "detector_hit_input",
                "detector_hit_ref_v1",
                "new",
                "hit_id",
                "spec_id",
                "failure_code",
                "subject_id",
                "danger_signal_input",
            ],
        ),
        _contract(
            "activation_ports",
            "Inward ports for host observation and external guard-state custody.",
            [
                "ObservedDanger",
                "DangerSensorPort",
                "GuardStatePort",
            ],
            [
                "observed_danger",
                "danger_sensor_port",
                "guard_state_port",
            ],
        ),
        _contract(
            "activation_use_case",
            "Guard activation through injected custody and host-observation ports.",
            [
                "subject_digest",
                "danger_receipt",
                "ActivationRequest",
                "activate_learned_guard",
            ],
            [
                "subject_digest",
                "danger_receipt",
                "activation_request",
                "activate_learned_guard",
            ],
        ),
        _contract(
            "admission",
            (
                "External-review eligibility and independent observation support. "
                "AuthorityEffect: None."
            ),
            [
                "ExternalAdmissionRequest",
                "from_value",
                "distinct_observations",
                "assess",
                "RawObservation",
                "support",
                "execute",
            ],
            [
                "external_admission_request",
                "from_value",
                "distinct_observations",
                "assess",
                "raw_observation",
                "support",
                "execute",
            ],
        ),
        _contract(
            "allostery",
            "Exact keyed-sensor Hill consensus. A decision grants no authority.",
            [
                "rational",
                "canonical",
                "HillParameters",
                "new",
                "response",
                "AllostericConsensusGate",
                "evaluate",
            ],
            [
                "rational",
                "canonical",
                "hill_parameters",
                "new",
                "response",
                "allosteric_consensus_gate",
                "evaluate",
            ],
        ),
        _contract(
            "anti_skill",
            (
                "Anti-Skill Specification and Mutation Fences.  AuthorityEffect: None.  Law 1: "
                "Seeder/Harvest algorithm produces PROPO..."
            ),
            [
                "FailureClass",
                "AntiSkillStatus",
                "is_admitted",
                "is_candidate",
                "is_active",
                "AntiSkillSpecV2",
                "propose",
                "promote_to_candidate",
                "admit_externally",
                "suspend",
                "retire",
            ],
            [
                "failure_class",
                "anti_skill_status",
                "is_admitted",
                "is_candidate",
                "is_active",
                "anti_skill_spec_v2",
                "propose",
                "promote_to_candidate",
            ],
        ),
        _contract(
            "authenticated",
            (
                "Explicit-key attestation custody. Authentication is relative to the supplied "
                "operator policy, never proof that an arb..."
            ),
            [
                "Purpose",
                "Binding",
                "TrustedKey",
                "TrustPolicy",
                "Attestation",
                "SignedEvidence",
                "bytes_digest",
                "signing_bytes",
                "VerifiedAttestation",
                "verify",
                "history",
                "execute",
            ],
            [
                "purpose",
                "binding",
                "trusted_key",
                "trust_policy",
                "attestation",
                "signed_evidence",
                "bytes_digest",
                "signing_bytes",
            ],
        ),
        _contract(
            "clonal_selection",
            "Detector idle counters, mutations and anergy proposals. No autonomous admission.",
            [
                "DetectorRule",
                "from_json",
                "to_dict",
                "apply_decay",
                "mutate",
                "stimulate",
                "autonomous_decay",
                "AnergyMonitor",
                "new",
                "record_benign_hit",
                "execute",
            ],
            [
                "detector_rule",
                "from_json",
                "to_dict",
                "apply_decay",
                "mutate",
                "stimulate",
                "autonomous_decay",
                "anergy_monitor",
            ],
        ),
        _contract(
            "danger_gate",
            (
                "Two-Signal Danger Gate and Activation Conjunction.  AuthorityEffect: None.  "
                "Constitutional Invariant (IMMUNE-002): Ac..."
            ),
            [
                "IndependentDangerSignal",
                "DangerGateVerdict",
                "TwoSignalDangerGate",
                "evaluate",
            ],
            [
                "independent_danger_signal",
                "danger_gate_verdict",
                "two_signal_danger_gate",
                "evaluate",
            ],
        ),
        _contract(
            "formulary",
            (
                "Legacy metadata registry for Anti-Skill Detectors.  AuthorityEffect: None.  "
                "Receipt strings record caller-supplied me..."
            ),
            [
                "AdmissionReceiptV1",
                "Formulary",
                "new",
                "register_candidate",
                "admit_with_receipt",
                "get",
                "list_active",
            ],
            [
                "admission_receipt_v1",
                "formulary",
                "new",
                "register_candidate",
                "admit_with_receipt",
                "get",
                "list_active",
            ],
        ),
        _contract(
            "host_checks",
            (
                "Separate host field/persona checks, preserving input order and character spans. "
                "Raw JSON ingress is strict; the sourc..."
            ),
            [
                "protected_field_loci",
                "persona_authority_leak_loci",
                "protected_field_spans",
            ],
            [
                "protected_field_loci",
                "persona_authority_leak_loci",
                "protected_field_spans",
            ],
        ),
        _contract(
            "independence",
            (
                "Independence checks over the fields consumed from typed signal records. These "
                "immutable projections do not replace th..."
            ),
            [
                "MatchEvidence",
                "from_bytes",
                "from_json",
                "new",
                "CharacterSpan",
                "DangerEvidence",
                "danger_type",
                "has_defects",
                "DetectorContext",
                "signal1_digest",
                "assert_signals_independent",
            ],
            [
                "match_evidence",
                "from_bytes",
                "from_json",
                "new",
                "character_span",
                "danger_evidence",
                "danger_type",
                "has_defects",
            ],
        ),
        _contract(
            "lib",
            (
                "Sovereign Rust Epistemic Immune System (EIS) Engine.  AuthorityEffect: None.  "
                "Implements the Four-Gate Epistemic Immu..."
            ),
            [
                "Refusal",
                "new",
            ],
            [
                "refusal",
                "new",
            ],
        ),
        _contract(
            "pharmacy_search",
            (
                "Deterministic, scope-bound pharmacy selection. Retrieval is not activation. "
                "Admission records are read from the compo..."
            ),
            [
                "rule_digest",
                "execute",
            ],
            [
                "rule_digest",
                "execute",
            ],
        ),
        _contract(
            "regulation",
            (
                "Exact native false-discovery policy, distinct from Python Signal-1 toxicity.  "
                "AuthorityEffect: None.  FP/(TP+FP) is a..."
            ),
            [
                "DetectorTelemetry",
                "TregSupervisor",
                "try_new",
                "max_false_discovery_proportion",
                "observed_false_discovery_proportion",
                "review",
            ],
            [
                "detector_telemetry",
                "treg_supervisor",
                "try_new",
                "max_false_discovery_proportion",
                "observed_false_discovery_proportion",
                "review",
            ],
        ),
        _contract(
            "signal_gate",
            (
                "Severity-aware signal law over checked evidence projections. Independence is "
                "established before disposition, includin..."
            ),
            [
                "DangerSeverity",
                "DangerDecision",
                "CategorizedDangerEvidence",
                "new",
                "from_bytes",
                "from_json",
                "DangerEvaluationResult",
                "decision",
                "is_suppressed",
                "evaluate_signals",
                "evaluate_independent",
            ],
            [
                "danger_severity",
                "danger_decision",
                "categorized_danger_evidence",
                "new",
                "from_bytes",
                "from_json",
                "danger_evaluation_result",
                "decision",
            ],
        ),
        _contract(
            "thymus",
            (
                "Thymus Gate: Central Tolerance Negative Selection.  AuthorityEffect: None.  Law "
                "2: An anti-skill that reacts to any s..."
            ),
            [
                "ThymusVerdict",
                "ThymusGate",
                "new",
                "standard_baseline",
                "screen",
            ],
            [
                "thymus_verdict",
                "thymus_gate",
                "new",
                "standard_baseline",
                "screen",
            ],
        ),
    )
}
