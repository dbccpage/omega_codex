"""Eligibility/custody tests; fixture certificates do not certify native math."""

from __future__ import annotations

import json
from dataclasses import replace
from fractions import Fraction

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland.domain.evidence import (
    CandidateCheckV1,
    CheckerVerdict,
    MeasurementStatus,
    ObstructionMeasurementV1,
    sha256_ref,
)
from omega_engine_woland.domain.intelligence_mining import (
    MinedCandidateV1,
    MiningObservationV1,
    ReplayedMiningEvidenceV1,
    canonical_bytes,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.intelligence_miner import mine_intelligence


def observation(trigger="EXACT_REPAIR", *, event="event-1", candidate_id="candidate-1"):
    return MiningObservationV1(
        candidate_id=candidate_id,
        candidate_bytes=canonical_bytes({"value": 7 if trigger == "EXACT_REPAIR" else 0}),
        carrier_bytes=canonical_bytes({"expected": 7, "scope": "single exact integer field"}),
        source_event_bytes=canonical_bytes({"event": event}),
        trigger=trigger,
        failure_class="" if trigger == "EXACT_REPAIR" else "WRONG_EXACT_VALUE",
        target_pattern="" if trigger == "EXACT_REPAIR" else "candidate.value != carrier.expected",
    )


class LocalReplay:
    """A local exact JSON-value checker and explicitly synthetic math evidence.

    This fixture reruns its value checker. Its fixed cochain/witness bytes test
    receipt custody only; production exact measurement stays behind the port.
    """

    def __init__(self, transform=lambda evidence, item: evidence):
        self.calls = []
        self.transform = transform

    def replay(self, item):
        self.calls.append(item.observation_ref)
        value = json.loads(item.candidate_bytes)["value"]
        expected = json.loads(item.carrier_bytes)["expected"]
        accepted = type(value) is int and type(expected) is int and value == expected
        verdict = CheckerVerdict.ACCEPTED if accepted else CheckerVerdict.REJECTED
        bindings = {
            "observation_ref": item.observation_ref,
            "candidate_content_sha256": item.subject_ref,
            "carrier_context_sha256": item.carrier_ref,
            "source_event_sha256": item.source_event_ref,
        }
        checker = canonical_bytes(
            {
                **bindings,
                "candidate_id": item.candidate_id,
                "checker_id": "local-exact-json-value-checker",
                "verdict": verdict.value,
                "failure_class": item.failure_class,
                "target_pattern": item.target_pattern,
                "trigger": item.trigger,
            }
        )
        certificate = b"synthetic-unit-fixture-certificate; no native mathematical claim"
        witness = b"synthetic-unit-fixture-joint-kernel-witness"
        evidence = ReplayedMiningEvidenceV1(
            observation_ref=item.observation_ref,
            candidate_check=CandidateCheckV1(
                verdict=verdict,
                candidate_id=item.candidate_id,
                candidate_content_sha256=item.subject_ref,
                checker_id="local-exact-json-value-checker",
                checker_receipt_bytes=checker,
                checker_receipt_sha256=sha256_ref(checker),
            ),
            measurement=ObstructionMeasurementV1(
                status=MeasurementStatus.MEASURED,
                backend="synthetic-port-fixture",
                phi1=Fraction(0),
                gamma2=Fraction(0),
                certificate_verified=True,
            ),
            measurement_receipt_bytes=canonical_bytes(
                {
                    **bindings,
                    "status": "MEASURED",
                    "certificate_verified": True,
                    "backend": "synthetic-port-fixture",
                    "phi1": "0",
                    "gamma2": "0",
                    "certificate_hex": certificate.hex(),
                    "certificate_sha256": sha256_ref(certificate),
                }
            ),
            joint_kernel_receipt_bytes=canonical_bytes(
                {
                    **bindings,
                    "status": "CERTIFIED",
                    "witness_hex": witness.hex(),
                    "witness_sha256": sha256_ref(witness),
                }
            ),
        )
        return Ok(self.transform(evidence, item))


def harvest(items, port=None, *, threshold=2):
    return mine_intelligence(tuple(items), replay_port=port, recurrence_threshold=threshold, native_support=DefaultNativeOperationPort())


def altered_receipt(evidence, field, key, value):
    raw = json.loads(getattr(evidence, field))
    raw[key] = value
    return replace(evidence, **{field: canonical_bytes(raw)})


def test_skill_requires_replay_and_persists_only_a_review_candidate():
    item = observation()
    port = LocalReplay()
    result = harvest([item], port)
    assert port.calls == [item.observation_ref]
    assert not result.residuals
    (candidate,) = result.candidates
    assert candidate.kind == "SKILL"
    assert candidate.status == "CANDIDATE"
    assert candidate.to_dict()["AuthorityEffect"] == "None"
    assert item.subject_ref in candidate.subject_refs
    assert item.carrier_ref in candidate.carrier_refs
    assert item.source_event_ref in candidate.evidence_refs
    assert len(candidate.evidence_refs) == 6


def test_unavailable_replay_is_an_explicit_residual():
    result = harvest([observation()])
    assert not result.candidates
    assert result.residuals[0].code == "MINING_REPLAY_UNAVAILABLE"


def test_host_refusal_stays_visible_without_minting():
    class RefusingHost:
        def replay(self, item):
            return Err(Refusal("NATIVE_HOST_UNAVAILABLE", "Exact host could not run."))

    result = harvest([observation()], RefusingHost())
    assert not result.candidates
    assert result.residuals[0].code == "NATIVE_HOST_UNAVAILABLE"


@pytest.mark.parametrize("trigger", ["KOROVIEV_REFUTATION", "FALSE_GREEN"])
def test_reproduced_typed_refutation_yields_an_inert_antibody(trigger):
    item = observation(trigger)
    result = harvest([item], LocalReplay())
    assert not result.residuals
    (candidate,) = result.candidates
    assert candidate.kind == "ANTIBODY"
    assert candidate.failure_class == "WRONG_EXACT_VALUE"
    assert candidate.status == "CANDIDATE"


def test_critic_label_without_host_refutation_cannot_mint_an_antibody():
    item = replace(
        observation("KOROVIEV_REFUTATION"), candidate_bytes=canonical_bytes({"value": 7})
    )
    result = harvest([item], LocalReplay())
    assert not result.candidates
    assert "not reproduced" in result.residuals[0].message


def test_repeated_source_event_cannot_meet_the_recurrence_threshold():
    first = observation("STRUCTURAL_DEFECT")
    repeated = replace(first, candidate_id="another-row-for-same-source-event")
    port = LocalReplay()
    result = harvest([first, first, repeated], port)
    assert len(port.calls) == 2
    assert result.distinct_observations == 2
    assert not result.candidates
    assert {item.code for item in result.residuals} == {"MINING_RECURRENCE_PENDING"}


def test_distinct_recurring_events_yield_a_rule_candidate_with_stable_identity():
    first = observation("STRUCTURAL_DEFECT", event="first-event")
    second = observation("STRUCTURAL_DEFECT", event="second-event")
    result = harvest([first, second], LocalReplay())
    assert not result.residuals
    (candidate,) = result.candidates
    assert candidate.kind == "INVARIANT_RULE"
    assert candidate.to_dict()["distinct_source_events"] == 2
    other = harvest(
        [
            observation("STRUCTURAL_DEFECT", event="third-event"),
            observation("STRUCTURAL_DEFECT", event="fourth-event"),
        ],
        LocalReplay(),
    ).candidates[0]
    assert other.candidate_ref == candidate.candidate_ref
    assert other.source_event_refs != candidate.source_event_refs
    with pytest.raises(ValueError, match="cannot admit"):
        replace(candidate, status="ADMITTED")


def test_batch_order_and_repeated_observations_do_not_change_harvest_bytes():
    first = observation()
    second = observation("FALSE_GREEN")
    a = harvest([first, second], LocalReplay())
    b = harvest([second, first, second], LocalReplay())
    assert canonical_bytes(a.to_dict()) == canonical_bytes(b.to_dict())


@pytest.mark.parametrize("threshold", [True, 1, 0, 2.0, "2"])
def test_threshold_is_an_exact_integer_at_least_two(threshold):
    with pytest.raises(ValueError, match="exact int"):
        harvest([], threshold=threshold)


@pytest.mark.parametrize(
    "field,key,value",
    [
        ("measurement_receipt_bytes", "observation_ref", sha256_ref(b"other observation")),
        ("measurement_receipt_bytes", "candidate_content_sha256", sha256_ref(b"other candidate")),
        ("measurement_receipt_bytes", "carrier_context_sha256", sha256_ref(b"other carrier")),
        ("measurement_receipt_bytes", "source_event_sha256", sha256_ref(b"other event")),
        ("measurement_receipt_bytes", "phi1", "1"),
        ("measurement_receipt_bytes", "gamma2", 0.0),
        ("measurement_receipt_bytes", "certificate_verified", 1),
        ("measurement_receipt_bytes", "certificate_sha256", sha256_ref(b"other certificate")),
        ("joint_kernel_receipt_bytes", "status", "NOT_MEASURED"),
        ("joint_kernel_receipt_bytes", "witness_hex", ""),
        ("joint_kernel_receipt_bytes", "witness_sha256", sha256_ref(b"other witness")),
    ],
)
def test_corrupt_measurement_or_joint_kernel_evidence_cannot_mint(field, key, value):
    port = LocalReplay(lambda evidence, item: altered_receipt(evidence, field, key, value))
    result = harvest([observation()], port)
    assert not result.candidates
    assert result.residuals[0].code == "MINING_EVIDENCE_REFUSED"


@pytest.mark.parametrize(
    "transform",
    [
        lambda evidence, item: replace(evidence, observation_ref=sha256_ref(b"wrong observation")),
        lambda evidence, item: replace(evidence, measurement=None),
        lambda evidence, item: replace(evidence, joint_kernel_receipt_bytes=b""),
        lambda evidence, item: replace(
            evidence, measurement=replace(evidence.measurement, phi1=Fraction(1))
        ),
        lambda evidence, item: replace(
            evidence, candidate_check=replace(evidence.candidate_check, candidate_id="swapped")
        ),
    ],
)
def test_replayed_flags_without_bound_evidence_cannot_mint_a_skill(transform):
    result = harvest([observation()], LocalReplay(transform))
    assert not result.candidates
    assert result.residuals[0].code == "MINING_EVIDENCE_REFUSED"


def test_contradictory_checker_receipt_and_duplicate_json_keys_are_refused():
    def corrupt(evidence, item):
        raw = evidence.candidate_check.checker_receipt_bytes.replace(
            b'"verdict":"ACCEPTED"', b'"verdict":"REJECTED","verdict":"ACCEPTED"'
        )
        return replace(
            evidence,
            candidate_check=replace(
                evidence.candidate_check,
                checker_receipt_bytes=raw,
                checker_receipt_sha256=sha256_ref(raw),
            ),
        )

    result = harvest([observation()], LocalReplay(corrupt))
    assert not result.candidates
    assert "duplicate receipt key" in result.residuals[0].message


def test_typed_failure_class_must_be_bound_to_the_exact_host_receipt():
    def corrupt(evidence, item):
        record = json.loads(evidence.candidate_check.checker_receipt_bytes)
        record["failure_class"] = "SOME_OTHER_FAILURE"
        raw = canonical_bytes(record)
        return replace(
            evidence,
            candidate_check=replace(
                evidence.candidate_check,
                checker_receipt_bytes=raw,
                checker_receipt_sha256=sha256_ref(raw),
            ),
        )

    result = harvest([observation("FALSE_GREEN")], LocalReplay(corrupt))
    assert not result.candidates
    assert "typed defect" in result.residuals[0].message


def test_domain_records_refuse_fake_authority_and_subclass_type_confusion():
    candidate = harvest([observation("FALSE_GREEN")], LocalReplay()).candidates[0]
    with pytest.raises(ValueError, match="cannot admit"):
        replace(candidate, authority_effect="PROMOTE")

    class OtherCandidate(MinedCandidateV1):
        pass

    other = OtherCandidate(
        **{name: getattr(candidate, name) for name in candidate.__dataclass_fields__}
    )
    assert candidate != other
    assert hash(candidate) != hash(other) or candidate != other
