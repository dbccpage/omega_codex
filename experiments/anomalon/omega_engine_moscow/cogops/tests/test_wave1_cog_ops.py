"""Wave 1 Topic 6 (cog_ops, Tier 2) verification tests.

AuthorityEffect: None.
GenesisEffect: None.
Zero mocks: uses explicit in-memory result/service classes only.
"""

from __future__ import annotations

import pathlib
import re
import sys
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import pytest
import yaml
from pydantic import ValidationError

COG_OPS_DIR = pathlib.Path(__file__).resolve().parents[1]
REPO_ROOT = pathlib.Path(__file__).resolve().parents[5]
MANIFEST_PATH = COG_OPS_DIR / "DECOMPOSITION_MANIFEST.yaml"
CONTRACTS_PATH = COG_OPS_DIR / "contracts.py"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from experiments.anomalon.moscow.cogops.contracts import (  # noqa: E402
    ALLOWED_CARRIER_CONTEXT_KEYS,
    CogOpsDispatchReceiptV1,
    CogOpsProbeEnvelopeV1,
    CogOpsRefusalV1,
    CountermeasureUidBindingV1,
    Tier2GraduationCandidateV1,
    WolandBoutPayloadV1,
    dispatch_to_woland,
    evaluate_tier2_graduation,
    to_woland_bout_payload,
)


@dataclass(frozen=True)
class _ErrPayload:
    code: str
    message: str


@dataclass(frozen=True)
class _FakeOutcome:
    is_err: bool
    _value: Any = None
    _err: Any = None

    def unwrap(self) -> Any:
        return self._value

    def unwrap_err(self) -> Any:
        return self._err


@dataclass(frozen=True)
class _FakeBoutResult:
    receipt_id: str


class _RaisingWolandService:
    def execute_bout(self, request: WolandBoutPayloadV1) -> Any:
        raise RuntimeError(f"transport unavailable for {request.task_key}")


class _RefusingWolandService:
    def execute_bout(self, request: WolandBoutPayloadV1) -> _FakeOutcome:
        return _FakeOutcome(
            is_err=True,
            _err=_ErrPayload(code="PRE_DISPATCH_REFUSED", message="fixture blocked"),
        )


class _AcceptingWolandService:
    def __init__(self) -> None:
        self.received_payloads: list[WolandBoutPayloadV1] = []

    def execute_bout(self, request: WolandBoutPayloadV1) -> _FakeOutcome:
        self.received_payloads.append(request)
        return _FakeOutcome(
            is_err=False,
            _value=_FakeBoutResult(receipt_id="rcpt-cog-ops-001"),
        )


def _sample_envelope() -> CogOpsProbeEnvelopeV1:
    return CogOpsProbeEnvelopeV1(
        subject_path="experiments/anomalon/cog_ops/DESIGN.md",
        subject_kind="markdown_spec",
        bout_id="bout-cog-001",
        findings=[
            {
                "probe_id": "authority_frontmatter",
                "code": "CLEAR",
                "path": "experiments/anomalon/cog_ops/DESIGN.md",
                "line": 3,
            }
        ],
        antibodies=[
            {
                "probe_id": "dossier_binding",
                "code": "CANDIDATE_CHECK",
                "repair_class": "binding_guard",
                "path": "experiments/anomalon/cog_ops/DESIGN.md",
                "line": 18,
                "authority_effect": "None",
            }
        ],
        evidence_receipt="receipt://cog_ops/bout-cog-001",
        terms_ref="terms://moscow.wave1/cog_ops/RQ-COG-01",
        authority_effect="None",
    )


def test_decomposition_manifest_parses_and_all_listed_paths_exist() -> None:
    manifest = yaml.safe_load(MANIFEST_PATH.read_text(encoding="utf-8"))

    assert manifest["schema_version"] == "moscow.wave1_decomposition_manifest.v1"
    assert manifest["topic"] == "cog_ops"
    assert manifest["tier"] == "tier2"
    assert str(manifest["authority_effect"]) == "None"
    assert str(manifest["genesis_effect"]) == "None"
    assert manifest["terms"]["holds_on"]
    assert manifest["terms"]["supplies_terms"]
    assert manifest["owned_pfp_paths"] == []
    assert manifest["owned_woland_paths"] == []

    open_decision_ids = {item["id"] for item in manifest["open_decisions"]}
    assert {"COG-DEC-01", "COG-DEC-02"} <= open_decision_ids

    negative_control_ids = {
        item["id"] for item in manifest["negative_controls_retained"]
    }
    assert {"WF53", "R2-R4"} <= negative_control_ids

    for rel_path in manifest["owned_cog_ops_paths"]:
        assert (REPO_ROOT / rel_path).exists(), f"missing owned path: {rel_path}"

    for entry in manifest["world_b_rust_owners"]:
        assert (REPO_ROOT / entry["path"]).exists(), (
            f"missing world_b_rust_owner: {entry['path']}"
        )

    for entry in manifest["read_only_dependencies"]:
        assert (REPO_ROOT / entry["path"]).exists(), (
            f"missing read_only_dependency: {entry['path']}"
        )

    for entry in manifest["world_c_python_references"]:
        assert pathlib.Path(entry["path"]).exists(), (
            f"missing world_c_python_reference: {entry['path']}"
        )
        assert entry["status"] == "DEFER_TIER2"


def test_cog_ops_artifacts_contain_no_forbidden_hype_or_prose_admission() -> None:
    forbidden_terms = (
        "proves",
        "guarantees",
        "mathematically verifies",
        "fundamentally",
        "true intelligence",
        "impossible",
        "universal",
        "flawless",
        "perfectly",
        "clearly",
        "obviously",
        "simply",
        "merely",
        "weaponized",
        "admission",
    )
    for artifact in (MANIFEST_PATH, CONTRACTS_PATH):
        text = artifact.read_text(encoding="utf-8")
        for term in forbidden_terms:
            assert re.search(rf"\b{re.escape(term)}\b", text, re.IGNORECASE) is None, (
                f"forbidden term {term!r} found in {artifact}"
            )


def test_probe_envelope_allowlist_projection_and_extra_key_refusal() -> None:
    envelope = _sample_envelope()
    payload = to_woland_bout_payload(envelope)

    assert payload.schema_version == "omega.woland.bout-request.v1"
    assert payload.fixture_mode is True
    assert payload.authority_effect == "None"
    assert payload.terms_ref == envelope.terms_ref
    assert set(payload.carrier_context.keys()) == ALLOWED_CARRIER_CONTEXT_KEYS
    assert "api_key" not in payload.carrier_context

    with pytest.raises(ValidationError):
        CogOpsProbeEnvelopeV1(
            **envelope.model_dump(),
            api_key="sk-secret-leak",  # type: ignore[call-arg]
        )

    with pytest.raises(ValidationError):
        CogOpsProbeEnvelopeV1(
            subject_path="a.md",
            subject_kind="markdown_spec",
            bout_id="bout-1",
            findings=[],
            antibodies=[],
            evidence_receipt="rcpt-1",
            terms_ref="terms://1",
            authority_effect="Authoritative",  # type: ignore[arg-type]
        )

    with pytest.raises(ValidationError):
        WolandBoutPayloadV1(
            objective="Check allowlist",
            task_key="cog_ops:bout-1",
            carrier_context={
                **payload.carrier_context,
                "secret_token": "should-fail",
            },
            fixture_mode=True,
            max_rounds=4,
            authority_effect="None",
            terms_ref="terms://1",
        )

    with pytest.raises(ValidationError):
        WolandBoutPayloadV1(
            objective="Check bool guard",
            task_key="cog_ops:bout-1",
            carrier_context=payload.carrier_context,
            fixture_mode=True,
            max_rounds=True,  # type: ignore[arg-type]
            authority_effect="None",
            terms_ref="terms://1",
        )


def test_dispatch_to_woland_fails_closed_when_absent_or_refusing() -> None:
    envelope = _sample_envelope()

    absent = dispatch_to_woland(envelope, None)
    assert isinstance(absent, CogOpsRefusalV1)
    assert absent.code == "EXECUTION_UNAVAILABLE"
    assert absent.authority_effect == "None"
    assert absent.is_err is True

    no_method = dispatch_to_woland(envelope, object())
    assert isinstance(no_method, CogOpsRefusalV1)
    assert no_method.code == "EXECUTION_UNAVAILABLE"
    assert no_method.authority_effect == "None"

    raised = dispatch_to_woland(envelope, _RaisingWolandService())
    assert isinstance(raised, CogOpsRefusalV1)
    assert raised.code == "EXECUTION_UNAVAILABLE"
    assert "RuntimeError" in raised.detail
    assert raised.authority_effect == "None"

    refused = dispatch_to_woland(envelope, _RefusingWolandService())
    assert isinstance(refused, CogOpsRefusalV1)
    assert refused.code == "EXECUTION_UNAVAILABLE"
    assert "PRE_DISPATCH_REFUSED" in refused.detail
    assert refused.authority_effect == "None"

    accepting = _AcceptingWolandService()
    dispatched = dispatch_to_woland(envelope, accepting)
    assert isinstance(dispatched, CogOpsDispatchReceiptV1)
    assert dispatched.status == "DISPATCHED"
    assert dispatched.receipt_id == "rcpt-cog-ops-001"
    assert dispatched.fixture_mode is True
    assert dispatched.authority_effect == "None"
    assert len(accepting.received_payloads) == 1
    assert (
        set(accepting.received_payloads[0].carrier_context.keys())
        == ALLOWED_CARRIER_CONTEXT_KEYS
    )


def test_countermeasure_uid_binding_enforces_bijection_and_rejects_dangling() -> None:
    known_exploits = frozenset(
        {
            "basis_cognitive_exploits:argument_exploit_patterns:1",
            "basis_cognitive_exploits:argument_exploit_patterns:2",
        }
    )
    known_countermeasures = frozenset(
        {
            "defense:formal_premise_validation",
            "defense:negative_control_matrix",
        }
    )

    valid = CountermeasureUidBindingV1(
        bindings=[
            {
                "exploit_uid": "basis_cognitive_exploits:argument_exploit_patterns:1",
                "countermeasure_uid": "defense:formal_premise_validation",
            },
            {
                "exploit_uid": "basis_cognitive_exploits:argument_exploit_patterns:2",
                "countermeasure_uid": "defense:negative_control_matrix",
            },
        ],
        known_exploit_uids=known_exploits,
        known_countermeasure_uids=known_countermeasures,
        detected_exploit_uids=[
            "basis_cognitive_exploits:argument_exploit_patterns:1"
        ],
        terms_ref="terms://pfp-ig-09/rq-cog-02",
        authority_effect="None",
    )
    assert len(valid.bindings) == 2
    assert valid.authority_effect == "None"

    # Dangling exploit UID
    with pytest.raises(ValidationError, match="dangling exploit_uid"):
        CountermeasureUidBindingV1(
            bindings=[
                {
                    "exploit_uid": "basis_cognitive_exploits:unknown:99",
                    "countermeasure_uid": "defense:formal_premise_validation",
                }
            ],
            known_exploit_uids=known_exploits,
            known_countermeasure_uids=known_countermeasures,
            terms_ref="terms://pfp-ig-09/rq-cog-02",
        )

    # Dangling countermeasure UID
    with pytest.raises(ValidationError, match="dangling countermeasure_uid"):
        CountermeasureUidBindingV1(
            bindings=[
                {
                    "exploit_uid": "basis_cognitive_exploits:argument_exploit_patterns:1",
                    "countermeasure_uid": "defense:unregistered",
                }
            ],
            known_exploit_uids=known_exploits,
            known_countermeasure_uids=known_countermeasures,
            terms_ref="terms://pfp-ig-09/rq-cog-02",
        )

    # Duplicate exploit UID
    with pytest.raises(ValidationError, match="duplicate exploit_uid"):
        CountermeasureUidBindingV1(
            bindings=[
                {
                    "exploit_uid": "basis_cognitive_exploits:argument_exploit_patterns:1",
                    "countermeasure_uid": "defense:formal_premise_validation",
                },
                {
                    "exploit_uid": "basis_cognitive_exploits:argument_exploit_patterns:1",
                    "countermeasure_uid": "defense:negative_control_matrix",
                },
            ],
            known_exploit_uids=known_exploits,
            known_countermeasure_uids=known_countermeasures,
            terms_ref="terms://pfp-ig-09/rq-cog-02",
        )

    # Duplicate countermeasure UID (many-to-one violation of 1-to-1 bijection)
    with pytest.raises(ValidationError, match="duplicate countermeasure_uid"):
        CountermeasureUidBindingV1(
            bindings=[
                {
                    "exploit_uid": "basis_cognitive_exploits:argument_exploit_patterns:1",
                    "countermeasure_uid": "defense:formal_premise_validation",
                },
                {
                    "exploit_uid": "basis_cognitive_exploits:argument_exploit_patterns:2",
                    "countermeasure_uid": "defense:formal_premise_validation",
                },
            ],
            known_exploit_uids=known_exploits,
            known_countermeasure_uids=known_countermeasures,
            terms_ref="terms://pfp-ig-09/rq-cog-02",
        )

    # Unbound detected exploit UID (PFP-IG-09)
    with pytest.raises(ValidationError, match="unbound detected exploit_uid"):
        CountermeasureUidBindingV1(
            bindings=[
                {
                    "exploit_uid": "basis_cognitive_exploits:argument_exploit_patterns:1",
                    "countermeasure_uid": "defense:formal_premise_validation",
                }
            ],
            known_exploit_uids=known_exploits,
            known_countermeasure_uids=known_countermeasures,
            detected_exploit_uids=[
                "basis_cognitive_exploits:argument_exploit_patterns:2"
            ],
            terms_ref="terms://pfp-ig-09/rq-cog-02",
        )


def test_tier2_quarantine_gate_blocks_wf53_and_r2_r4_negative_controls() -> None:
    wf53_result = evaluate_tier2_graduation(
        matched_spend_delta=Fraction(0),
        baseline_id="direct_with_public_checks",
        terms_ref="terms://tier2/wf53",
    )
    assert isinstance(wf53_result, CogOpsRefusalV1)
    assert wf53_result.code == "TIER2_QUARANTINED"
    assert wf53_result.authority_effect == "None"

    r2_r4_result = evaluate_tier2_graduation(
        matched_spend_delta=Fraction(-1, 1000),
        baseline_id="direct_with_public_checks",
        terms_ref="terms://tier2/r2_r4",
    )
    assert isinstance(r2_r4_result, CogOpsRefusalV1)
    assert r2_r4_result.code == "TIER2_QUARANTINED"
    assert r2_r4_result.authority_effect == "None"

    wrong_baseline = evaluate_tier2_graduation(
        matched_spend_delta=Fraction(1, 5),
        baseline_id="unmatched_baseline",
        terms_ref="terms://tier2/baseline",
    )
    assert isinstance(wrong_baseline, CogOpsRefusalV1)
    assert wrong_baseline.code == "TIER2_QUARANTINED"

    with pytest.raises(TypeError, match="Fraction"):
        evaluate_tier2_graduation(
            matched_spend_delta=0.25,  # type: ignore[arg-type]
            baseline_id="direct_with_public_checks",
            terms_ref="terms://tier2/no_float",
        )

    candidate = evaluate_tier2_graduation(
        matched_spend_delta=Fraction(1, 10),
        baseline_id="direct_with_public_checks",
        terms_ref="terms://tier2/candidate",
    )
    assert isinstance(candidate, Tier2GraduationCandidateV1)
    assert candidate.status == "ELIGIBLE_FOR_HUMAN_REVIEW"
    assert candidate.authority_effect == "None"
