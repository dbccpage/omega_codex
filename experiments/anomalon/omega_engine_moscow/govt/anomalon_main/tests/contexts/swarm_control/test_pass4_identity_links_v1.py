"""P3-02: immutable five-domain identity links and separated status axes."""

from __future__ import annotations

import json
from dataclasses import FrozenInstanceError, replace

import pytest

from omega_engine_governance.domain import swarm_control
from omega_engine_governance.domain.swarm_control.evidence_status import (
    EvidenceStatus,
)
from omega_engine_governance.domain.swarm_control.identity_links_v1 import (
    APPLICATION_NOT_YET_CREATED,
    DECISION_NOT_YET_CREATED,
    MAX_IDENTITY_LINKS_BYTES,
    MAX_IDENTITY_SCHEMA_CHARS,
    IdentityLinksV1,
    canonical_identity_links_bytes,
    identity_links_sha256,
    identity_ref_from_bytes,
    parse_identity_links_v1,
    verify_identity_links_v1,
)
from omega_engine_governance.domain.swarm_control.lifecycle_status_v1 import (
    LifecycleStatusV1,
)
from omega_engine_governance.domain.swarm_control.authority_effect_v1 import (
    AuthorityEffectV1,
)
from omega_engine_governance.domain.swarm_control.decision_status_v1 import (
    DecisionStatusV1,
)
from omega_engine_governance.domain.swarm_control.identity_contract_error import (
    IdentityContractError,
)
from omega_engine_governance.domain.swarm_control.identity_domain_v1 import (
    IdentityDomainV1,
)
from omega_engine_governance.domain.swarm_control.identity_ref_v1 import (
    IdentityRefV1,
)
from omega_engine_governance.domain.swarm_control.identity_slot_v1 import (
    IdentitySlotV1,
)
from omega_engine_governance.domain.swarm_control.not_yet_created import (
    NotYetCreated,
)
from omega_engine_governance.domain.swarm_control.terminal_status_v1 import (
    TerminalStatusV1,
)

GOLDEN_DECLARED = (
    b'{"application":{"slot":"application","status":"NOT_YET_CREATED"},'
    b'"decision":{"slot":"decision","status":"NOT_YET_CREATED"},'
    b'"evidence":{"slot":"evidence","status":"NOT_YET_CREATED"},'
    b'"execution":{"slot":"execution","status":"NOT_YET_CREATED"},'
    b'"presentation":{"digest":"2222222222222222222222222222222222222222'
    b'222222222222222222222222","domain":"presentation","schema":"presentation.v1"},'
    b'"problem":{"digest":"1111111111111111111111111111111111111111111111111111111111111111",'
    b'"domain":"problem","schema":"problem.v1"},"schema":"omega.identity_links.v1"}'
)
GOLDEN_DECLARED_SHA256 = (
    "a2465be2731ffc51895211b0b0d96fe7275a1e5ecbc25d39bc5df197fb1fc5ac"
)

def _ref(domain: IdentityDomainV1, digit: str) -> IdentityRefV1:
    return IdentityRefV1(domain, f"{domain.value}.v1", digit * 64)

def _declared() -> IdentityLinksV1:
    return IdentityLinksV1(
        problem=_ref(IdentityDomainV1.PROBLEM, "1"),
        presentation=_ref(IdentityDomainV1.PRESENTATION, "2"),
    )

def test_canonical_identity_links_golden_bytes_and_digest() -> None:
    links = _declared()
    assert canonical_identity_links_bytes(links) == GOLDEN_DECLARED
    assert identity_links_sha256(links) == GOLDEN_DECLARED_SHA256
    assert verify_identity_links_v1(GOLDEN_DECLARED, GOLDEN_DECLARED_SHA256) == links

def test_canonical_parser_round_trips_and_refuses_noncanonical_bytes() -> None:
    assert canonical_identity_links_bytes(parse_identity_links_v1(GOLDEN_DECLARED)) == (
        GOLDEN_DECLARED
    )
    for bad in (
        b" " + GOLDEN_DECLARED,
        GOLDEN_DECLARED + b"\n",
        b"\xef\xbb\xbf" + GOLDEN_DECLARED,
        GOLDEN_DECLARED.replace(b'"application"', b'"application" ', 1),
    ):
        with pytest.raises(IdentityContractError):
            parse_identity_links_v1(bad)

def test_identity_domains_cannot_be_substituted_or_flattened() -> None:
    problem = _ref(IdentityDomainV1.PROBLEM, "1")
    presentation = _ref(IdentityDomainV1.PRESENTATION, "2")
    with pytest.raises(IdentityContractError):
        IdentityLinksV1(problem=presentation, presentation=problem)
    with pytest.raises(IdentityContractError):
        IdentityLinksV1(  # type: ignore[arg-type]
            problem={"digest": "1" * 64}, presentation=presentation
        )
    with pytest.raises(IdentityContractError):
        IdentityLinksV1(  # type: ignore[arg-type]
            problem="1" * 64, presentation=presentation
        )

    same_problem = IdentityRefV1(IdentityDomainV1.PROBLEM, "same.v1", "a" * 64)
    same_presentation = IdentityRefV1(
        IdentityDomainV1.PRESENTATION, "same.v1", "a" * 64
    )
    wire = canonical_identity_links_bytes(
        IdentityLinksV1(same_problem, same_presentation)
    )
    assert b'"domain":"problem"' in wire
    assert b'"domain":"presentation"' in wire

def test_identity_links_refuse_future_decision_fabrication() -> None:
    links = _declared()
    decision = _ref(IdentityDomainV1.DECISION, "5")
    for field in ("decision", "application"):
        with pytest.raises(IdentityContractError):
            replace(links, **{field: decision})
    with pytest.raises(IdentityContractError):
        replace(links, decision=NotYetCreated(IdentitySlotV1.APPLICATION))
    with pytest.raises(TypeError):
        NotYetCreated(  # type: ignore[call-arg]
            IdentitySlotV1.DECISION, EvidenceStatus.NOT_ATTEMPTED
        )
    assert links.decision is DECISION_NOT_YET_CREATED
    assert links.application is APPLICATION_NOT_YET_CREATED

@pytest.mark.parametrize(
    "digest",
    ["", "a" * 63, "a" * 65, "A" * 64, "g" * 64, "0" * 64, "sha256:" + "a" * 64],
)
def test_identity_ref_refuses_malformed_or_sentinel_digest(digest: str) -> None:
    with pytest.raises(IdentityContractError):
        IdentityRefV1(IdentityDomainV1.PROBLEM, "problem.v1", digest)

def test_exact_base_types_and_subclasses_refuse() -> None:
    class StringSubclass(str):
        pass

    class BytesSubclass(bytes):
        pass

    class RefSubclass(IdentityRefV1):
        pass

    with pytest.raises(IdentityContractError):
        IdentityRefV1(IdentityDomainV1.PROBLEM, StringSubclass("problem.v1"), "1" * 64)
    with pytest.raises(IdentityContractError):
        RefSubclass(IdentityDomainV1.PROBLEM, "problem.v1", "1" * 64)
    with pytest.raises(IdentityContractError):
        parse_identity_links_v1(BytesSubclass(GOLDEN_DECLARED))

def test_frozen_values_and_behavior_boundaries_refuse_mutation() -> None:
    links = _declared()
    with pytest.raises(FrozenInstanceError):
        links.problem = _ref(IdentityDomainV1.PROBLEM, "9")  # type: ignore[misc]

    tampered = _declared()
    object.__setattr__(tampered.problem, "digest", "0" * 64)
    with pytest.raises(IdentityContractError):
        canonical_identity_links_bytes(tampered)
    with pytest.raises(IdentityContractError):
        identity_links_sha256(tampered)

def test_temporal_extension_returns_new_links_without_rewriting_prior() -> None:
    declared = _declared()
    declared_bytes = canonical_identity_links_bytes(declared)
    declared_digest = identity_links_sha256(declared)

    with pytest.raises(IdentityContractError):
        declared.with_evidence(_ref(IdentityDomainV1.EVIDENCE, "4"))
    proposed = declared.with_execution(_ref(IdentityDomainV1.EXECUTION, "3"))
    verified = proposed.with_evidence(_ref(IdentityDomainV1.EVIDENCE, "4"))

    assert canonical_identity_links_bytes(declared) == declared_bytes
    assert identity_links_sha256(declared) == declared_digest
    assert proposed.problem == declared.problem
    assert proposed.presentation == declared.presentation
    assert verified.problem == declared.problem
    assert verified.presentation == declared.presentation
    assert (
        len(
            {
                declared_digest,
                identity_links_sha256(proposed),
                identity_links_sha256(verified),
            }
        )
        == 3
    )
    with pytest.raises(IdentityContractError):
        proposed.with_execution(_ref(IdentityDomainV1.EXECUTION, "5"))
    with pytest.raises(IdentityContractError):
        verified.with_evidence(_ref(IdentityDomainV1.EVIDENCE, "6"))

def test_identity_ref_digest_is_domain_separated() -> None:
    payload = b"same source bytes"
    problem = identity_ref_from_bytes(IdentityDomainV1.PROBLEM, "source.v1", payload)
    presentation = identity_ref_from_bytes(
        IdentityDomainV1.PRESENTATION, "source.v1", payload
    )
    assert problem.digest != presentation.digest
    with pytest.raises(IdentityContractError):
        identity_ref_from_bytes(  # type: ignore[arg-type]
            IdentityDomainV1.PROBLEM, "source.v1", bytearray(payload)
        )

def test_parser_refuses_duplicate_unknown_missing_and_nonstring_values() -> None:
    duplicate = GOLDEN_DECLARED[:-1] + b',"schema":"omega.identity_links.v1"}'
    unknown = GOLDEN_DECLARED[:-1] + b',"unknown":"x"}'
    root = json.loads(GOLDEN_DECLARED)
    del root["decision"]
    missing = json.dumps(root, sort_keys=True, separators=(",", ":")).encode("ascii")
    number = GOLDEN_DECLARED.replace(b'"problem.v1"', b"1", 1)
    for bad in (duplicate, unknown, missing, number):
        with pytest.raises(IdentityContractError):
            parse_identity_links_v1(bad)

def test_verified_digest_refuses_valid_but_substituted_identity_bytes() -> None:
    substituted = GOLDEN_DECLARED.replace(b"1" * 64, b"3" * 64, 1)
    parsed = parse_identity_links_v1(substituted)
    assert parsed.problem.digest == "3" * 64
    with pytest.raises(IdentityContractError, match="IDENTITY_LINK_DIGEST_MISMATCH"):
        verify_identity_links_v1(substituted, GOLDEN_DECLARED_SHA256)
    for bad_expected in ("", "0" * 64, "A" * 64):
        with pytest.raises(IdentityContractError):
            verify_identity_links_v1(GOLDEN_DECLARED, bad_expected)

def test_parser_size_ceiling_and_bytes_requirement() -> None:
    with pytest.raises(IdentityContractError):
        parse_identity_links_v1("{}")  # type: ignore[arg-type]
    with pytest.raises(IdentityContractError):
        parse_identity_links_v1(b" " * (MAX_IDENTITY_LINKS_BYTES + 1))

def test_every_constructible_schema_round_trips_within_envelope_ceiling() -> None:
    schema = "s" * MAX_IDENTITY_SCHEMA_CHARS
    links = IdentityLinksV1(
        IdentityRefV1(IdentityDomainV1.PROBLEM, schema, "1" * 64),
        IdentityRefV1(IdentityDomainV1.PRESENTATION, schema, "2" * 64),
    )
    wire = canonical_identity_links_bytes(links)
    assert len(wire) < MAX_IDENTITY_LINKS_BYTES
    assert parse_identity_links_v1(wire) == links
    with pytest.raises(IdentityContractError):
        IdentityRefV1(
            IdentityDomainV1.PROBLEM,
            "s" * (MAX_IDENTITY_SCHEMA_CHARS + 1),
            "1" * 64,
        )

def test_status_domains_are_distinct_and_exported_publicly() -> None:
    assert LifecycleStatusV1.PROPOSED.value == "PROPOSED"
    assert TerminalStatusV1.OPEN_OBSTRUCTION.value == "OpenObstruction"
    assert TerminalStatusV1.REFUSED.value == "REFUSED"
    assert DecisionStatusV1.NOT_YET_CREATED.value == "NOT_YET_CREATED"
    assert AuthorityEffectV1.NONE.value == "None"
    assert EvidenceStatus.MISSING is not TerminalStatusV1.REFUSED
    assert swarm_control.IdentityLinksV1 is IdentityLinksV1
    assert swarm_control.parse_identity_links_v1 is parse_identity_links_v1

def test_swarm_control_canonical_module_identity() -> None:
    from omega_engine_governance.domain import swarm_control as pkg
    from omega_engine_governance.domain.swarm_control import (
        identity_links_v1 as id_mod,
    )

    assert pkg.IdentityRefV1 is id_mod.IdentityRefV1
    assert pkg.IdentityLinksV1 is id_mod.IdentityLinksV1
    assert pkg.EvidenceStatus is not None
    assert pkg.WorkPacketV1 is not None
