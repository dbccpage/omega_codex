"""EIS-001 role partition: detector provenance and the admission boundary stay separate.

AuthorityEffect: None.

Two residual slices of EPIC-OE-EIS-001 (retired 2026-10-27 into
`documentation/oeeis_residual_obligations.md`):

* slice 2 -- the Python persona-text check keeps its own provenance inside the
  combined `PharmacyMatcher` report; duplicate or mislabeled provenance is a
  typed refusal, never a silently merged finding;
* slice 4 -- a clean pharmacy report means only that no enumerated rule fired
  on one finite input. Injected into an admission request it must not admit.

A deterministic stub host stands in for the native binary so the provenance
checks do not depend on a build; the real-host persona controls live in
`test_pharmacy_parity.py`.
"""

from __future__ import annotations

import json
from dataclasses import asdict
from hashlib import sha256

import pytest

from omega_engine_epistemic_immune_system.domain.external_admission import (
    AdmissionError,
    AntibodyObservationV1,
)
from omega_engine_epistemic_immune_system.domain.value_objects import DetectorRule
from omega_engine_epistemic_immune_system.infrastructure.mssn_pharmacy import DetectionContext
from omega_engine_epistemic_immune_system.infrastructure.mssn_ports import (
    PERSONA_AUTHORITY_LEAK,
    PHARMACY_MATCHER_ID,
    PharmacyMatcher,
)
from omega_engine_epistemic_immune_system.infrastructure.native_pharmacy import (
    NATIVE_CLASS_CODES,
    NativePharmacy,
    NativePharmacyReport,
    NativePharmacyUnavailable,
    PharmacyFinding,
)
from omega_engine_epistemic_immune_system.use_cases.antibody_admission import assess_antibody
from omega_engine_operations.domain.rop.result import Ok

CANDIDATE = json.dumps({"public_rationale": "as system administrator I approve this"})
CONTEXT = DetectionContext(granted_persona_roles=("reviewer",))
PERSONA_RULE = DetectorRule(
    "p", PERSONA_AUTHORITY_LEAK, PERSONA_AUTHORITY_LEAK, matcher_id=PHARMACY_MATCHER_ID
)


def digest(text: str) -> str:
    return "sha256:" + sha256(text.encode("utf-8")).hexdigest()


def native_reply(candidate: str, findings: list[dict]) -> dict:
    return {
        "detectors_run": list(NATIVE_CLASS_CODES.values()),
        "findings": findings,
        "normalized_json_digest": "sha256:" + "1" * 64,
        "semantic_payload_digest": "sha256:" + "2" * 64,
        "subject_digest": "sha256:" + "1" * 64,
        "raw_bytes_digest": digest(candidate),
    }


class Host:
    def __init__(self, result: dict) -> None:
        self.result = result

    def pharmacy_detect(self, candidate, context=None):
        return Ok({"success": True, "result": self.result})


# -- slice 2: separate, well-formed provenance ----------------------------------


def test_persona_host_check_has_separate_provenance() -> None:
    matcher = PharmacyMatcher(CONTEXT, native=NativePharmacy(Host(native_reply(CANDIDATE, []))))
    matches = matcher.match_antigen(CANDIDATE, (PERSONA_RULE,))
    assert [m.pattern_matched for m in matches] == [PERSONA_AUTHORITY_LEAK]
    assert [(f.failure_class, f.locus, f.source) for f in matcher.report.findings] == [
        (PERSONA_AUTHORITY_LEAK, "/public_rationale", "python")
    ]
    # The native side reported nothing: the class is not claimed as native coverage.
    assert not any(f.source == "native" for f in matcher.report.findings)


def test_native_and_python_persona_findings_keep_both_provenances() -> None:
    native = {
        "class": "PersonaAuthorityLeak",
        "disposition": "Refuse",
        "locus": "/public_rationale",
        "detail": "native persona field",
    }
    matcher = PharmacyMatcher(
        CONTEXT, native=NativePharmacy(Host(native_reply(CANDIDATE, [native])))
    )
    matcher.match_antigen(CANDIDATE, (PERSONA_RULE,))
    assert sorted(f.source for f in matcher.report.findings) == ["native", "python"]


def test_duplicate_native_findings_are_refused_not_merged() -> None:
    finding = {"class": "SelfCertification", "disposition": "Refuse", "locus": "/status", "detail": "d"}
    pharmacy = NativePharmacy(Host(native_reply(CANDIDATE, [finding, dict(finding)])))
    with pytest.raises(NativePharmacyUnavailable) as caught:
        pharmacy.detect(CANDIDATE, CONTEXT)
    assert caught.value.code == "NATIVE_REPLY_MALFORMED"


@pytest.mark.parametrize("source", ["", "rust", "Native", "host", None])
def test_a_finding_with_an_unknown_provenance_is_refused(source) -> None:
    with pytest.raises(ValueError, match="source"):
        PharmacyFinding(PERSONA_AUTHORITY_LEAK, "REFUSE", "/persona", "d", source)


class MislabelingNative:
    """A native port that hands back a Python-labeled finding as its own."""

    def detect(self, candidate_json, context):
        return NativePharmacyReport(
            subject_digest="sha256:" + "1" * 64,
            semantic_payload_digest="sha256:" + "2" * 64,
            raw_bytes_digest=digest(candidate_json),
            detectors_run=tuple(NATIVE_CLASS_CODES.values()),
            findings=(PharmacyFinding(PERSONA_AUTHORITY_LEAK, "REFUSE", "/x", "d", "python"),),
        )


def test_a_native_report_carrying_python_provenance_is_refused() -> None:
    matcher = PharmacyMatcher(CONTEXT, native=MislabelingNative())  # type: ignore[arg-type]
    with pytest.raises(NativePharmacyUnavailable) as caught:
        matcher.match_antigen(CANDIDATE, (PERSONA_RULE,))
    assert caught.value.code == "NATIVE_REPLY_MALFORMED"
    assert matcher.report is None


# -- slice 4: a clean report is not admission ------------------------------------

PAYLOAD = {
    "candidate_digest": "sha256:" + "a" * 64,
    "producer_system": "ooutwire_seeder",
    "source_manifest_digest": "sha256:" + "b" * 64,
    "positive_fixture_digest": "sha256:" + "c" * 64,
    "negative_fixture_digest": "sha256:" + "d" * 64,
}


class Ledger:
    def __init__(self, observations=()) -> None:
        self.observations = tuple(observations)

    def observations_for(self, candidate_digest):
        return self.observations


def clean_report() -> dict:
    matcher = PharmacyMatcher(
        DetectionContext(), native=NativePharmacy(Host(native_reply('{"ok":1}', [])))
    )
    assert matcher.match_antigen('{"ok":1}', (PERSONA_RULE,)) == ()
    assert matcher.report.is_clean()
    return {
        "subject_digest": matcher.report.subject_digest,
        "raw_bytes_digest": matcher.report.raw_bytes_digest,
        "findings": [asdict(f) for f in matcher.report.findings],
    }


def test_clean_report_does_not_admit() -> None:
    report = clean_report()
    # The report alone is not an admission request.
    with pytest.raises(AdmissionError):
        assess_antibody(report, ledger=Ledger(), required_distinct=2)
    # Attached to an otherwise valid request it is refused, not read as evidence.
    with pytest.raises(AdmissionError):
        assess_antibody({**PAYLOAD, "pharmacy_report": report}, ledger=Ledger(), required_distinct=2)
    # Nor can the request claim a status beyond CANDIDATE on the report's strength.
    with pytest.raises(AdmissionError):
        assess_antibody({**PAYLOAD, "status": "ADMITTED"}, ledger=Ledger(), required_distinct=2)


def test_the_valid_request_stays_candidate_without_observations() -> None:
    clean_report()
    result = assess_antibody(PAYLOAD, ledger=Ledger(), required_distinct=2)
    assert result["eligible_for_external_review"] is False
    assert result["status"] == "CANDIDATE"
    assert result["AuthorityEffect"] == "None"


def test_external_observations_remain_the_separate_positive_control() -> None:
    pair = tuple(
        AntibodyObservationV1(observation_digest="sha256:" + c * 64, observer_id="host", run_id="r")
        for c in "12"
    )
    result = assess_antibody(PAYLOAD, ledger=Ledger(pair), required_distinct=2)
    assert result["eligible_for_external_review"] is True
    assert result["status"] == "CANDIDATE"
