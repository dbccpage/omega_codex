"""Mutation-sensitive tests for the pure OEOS task aggregate."""

from __future__ import annotations

from dataclasses import replace

import pytest

from omega_engine_operating_system.domain import (
    ALLOWED_TRANSITIONS,
    ActionLimitsV1,
    CapabilityFacetV1,
    CapabilityRecordV1,
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    FacetStateV1,
    HarnessEventV1,
    TaskAggregateV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    TaskStateV1,
    digest_payload,
    verify_event_chain,
)

DIGEST = "sha256:" + ("a" * 64)
OTHER_DIGEST = "sha256:" + ("b" * 64)
STAMP = "2026-09-08T08:00:00.000000Z"


def facet(state: FacetStateV1) -> CapabilityFacetV1:
    return CapabilityFacetV1(
        state,
        None if state is FacetStateV1.UNKNOWN else DIGEST,
    )


def snapshot() -> CapabilitySnapshotV1:
    return CapabilitySnapshotV1(
        snapshot_id="snapshot-001",
        captured_at_utc=STAMP,
        capabilities=(
            CapabilityRecordV1(
                capability_id="fixture-oewas",
                capability_kind="executor",
                registered=facet(FacetStateV1.OBSERVED_TRUE),
                configured=facet(FacetStateV1.OBSERVED_TRUE),
                reachable=facet(FacetStateV1.UNKNOWN),
                healthy=facet(FacetStateV1.OBSERVED_FALSE),
                authorized=facet(FacetStateV1.UNKNOWN),
            ),
        ),
    )


def envelope(**changes) -> TaskEnvelopeV1:
    values = {
        "task_id": "task-001",
        "idempotency_key": "idem-001",
        "task_family": "code.review",
        "repository": "dbccpage/anomalonpy",
        "repository_head_sha": "1" * 40,
        "encrypted_request_ref": EncryptedArtifactRefV1(
            plaintext_sha256=DIGEST,
            encrypted_envelope_digest=OTHER_DIGEST,
            artifact_schema="omega.oeos.prompt.v1",
            protector_id="fixture-protector.v1",
            byte_length=12,
        ),
        "requested_skills": ("techne-github",),
        "action_limits": ActionLimitsV1(False, 20, 600, 0),
        "policy_digest": OTHER_DIGEST,
    }
    values.update(changes)
    return TaskEnvelopeV1(**values)


def submitted() -> TaskAggregateV1:
    return TaskAggregateV1.submit(envelope(), snapshot(), STAMP)


def payload(label: str) -> str:
    return digest_payload("omega.oeos.test-payload.v1", {"label": label})


def test_contracts_reject_coercion_unknown_facets_and_nondeterministic_lists() -> None:
    with pytest.raises(TaskInvariantError, match="exact bool"):
        ActionLimitsV1(1, 20, 600, 0)  # type: ignore[arg-type]
    with pytest.raises(TaskInvariantError, match="exact integer"):
        ActionLimitsV1(False, True, 600, 0)  # type: ignore[arg-type]
    with pytest.raises(TaskInvariantError, match="sorted and unique"):
        envelope(requested_skills=("z", "a"))
    with pytest.raises(TaskInvariantError, match="unknown facet"):
        CapabilityFacetV1(FacetStateV1.UNKNOWN, DIGEST)
    with pytest.raises(TaskInvariantError, match="evidence_digest"):
        CapabilityFacetV1(FacetStateV1.OBSERVED_TRUE, None)
    with pytest.raises(TaskInvariantError, match="canonical UTC"):
        CapabilitySnapshotV1("snapshot-001", "2026-09-08T08:00:00Z", ())


def test_domain_values_refuse_cross_type_equality_even_against_an_impostor() -> None:
    class Impostor:
        def __eq__(self, other):
            del other
            return True

    value = ActionLimitsV1(False, 20, 600, 0)
    assert value.__eq__(Impostor()) is False
    assert value != Impostor()
    assert value == ActionLimitsV1(False, 20, 600, 0)
    reference = envelope().encrypted_request_ref
    assert reference.__eq__(Impostor()) is False
    assert EncryptedArtifactRefV1.from_canonical(reference.to_canonical()) == reference


def test_encrypted_artifact_reference_rejects_unknown_fields_and_authority() -> None:
    value = envelope().encrypted_request_ref.to_canonical()
    value["phantom"] = True
    with pytest.raises(TaskInvariantError) as unknown:
        EncryptedArtifactRefV1.from_canonical(value)
    assert unknown.value.code == "INVALID_ENCRYPTED_ARTIFACT_REF"
    with pytest.raises(TaskInvariantError) as authority:
        EncryptedArtifactRefV1(
            DIGEST,
            OTHER_DIGEST,
            "omega.oeos.prompt.v1",
            "fixture-protector.v1",
            12,
            authority_effect="Promote",
        )
    assert authority.value.code == "AUTHORITY_EFFECT_FORBIDDEN"


def test_capability_facets_are_independent_and_round_trip_exactly() -> None:
    value = snapshot()
    replay = CapabilitySnapshotV1.from_canonical(value.to_canonical())
    assert replay == value
    record = replay.capabilities[0]
    assert record.registered.state is FacetStateV1.OBSERVED_TRUE
    assert record.reachable.state is FacetStateV1.UNKNOWN
    assert record.healthy.state is FacetStateV1.OBSERVED_FALSE
    assert record.authorized.state is FacetStateV1.UNKNOWN
    assert len({value.canonical_digest, envelope().canonical_digest}) == 2


def test_transition_graph_is_closed_and_completion_cannot_skip_verification() -> None:
    assert set(ALLOWED_TRANSITIONS) == set(TaskStateV1)
    assert TaskStateV1.COMPLETED not in ALLOWED_TRANSITIONS[TaskStateV1.RUNNING]
    assert ALLOWED_TRANSITIONS[TaskStateV1.COMPLETED] == frozenset()
    assert ALLOWED_TRANSITIONS[TaskStateV1.REFUSED] == frozenset()
    assert ALLOWED_TRANSITIONS[TaskStateV1.FAILED] == frozenset()
    assert ALLOWED_TRANSITIONS[TaskStateV1.CANCELLED] == frozenset()

    task = submitted().transition(
        TaskStateV1.QUEUED, occurred_at_utc=STAMP, payload_digest=payload("queued")
    )
    task = task.transition(
        TaskStateV1.PREFLIGHT,
        occurred_at_utc=STAMP,
        payload_digest=payload("preflight"),
    )
    task = task.transition(
        TaskStateV1.RUNNING, occurred_at_utc=STAMP, payload_digest=payload("running")
    )
    with pytest.raises(TaskInvariantError) as refusal:
        task.transition(
            TaskStateV1.COMPLETED,
            occurred_at_utc=STAMP,
            payload_digest=payload("illegal"),
        )
    assert refusal.value.code == "ILLEGAL_TASK_TRANSITION"


def test_event_chain_detects_payload_link_order_and_state_mutations() -> None:
    task = submitted().transition(
        TaskStateV1.QUEUED, occurred_at_utc=STAMP, payload_digest=payload("queued")
    )
    assert verify_event_chain(task.events) is TaskStateV1.QUEUED

    original = task.events[1].to_canonical()
    for field, replacement_value in (
        ("payload_digest", OTHER_DIGEST),
        ("previous_event_digest", OTHER_DIGEST),
        ("to_state", "COMPLETED"),
        ("sequence", 9),
    ):
        mutated = dict(original)
        mutated[field] = replacement_value
        with pytest.raises(TaskInvariantError):
            HarnessEventV1.from_canonical(mutated)

    with pytest.raises(TaskInvariantError):
        verify_event_chain(tuple(reversed(task.events)))


def test_same_state_evidence_does_not_make_an_illegal_transition_legal() -> None:
    task = submitted().record(
        "OPERATOR_OUTCOME_RECORDED",
        occurred_at_utc=STAMP,
        payload_digest=payload("outcome"),
    )
    assert task.state is TaskStateV1.SUBMITTED
    assert task.version == 2
    assert verify_event_chain(task.events) is TaskStateV1.SUBMITTED

    # Recomputing the digest cannot legitimize an illegal graph edge.
    event = task.events[-1]
    fields = event.to_canonical()
    fields["to_state"] = "COMPLETED"
    digest_fields = dict(fields)
    digest_fields.pop("event_digest")
    fields["event_digest"] = digest_payload(event.schema, digest_fields)
    forged = HarnessEventV1.from_canonical(fields)
    with pytest.raises(TaskInvariantError, match="transition"):
        verify_event_chain((task.events[0], forged))


def test_aggregate_rejects_a_snapshot_that_disagrees_with_its_chain() -> None:
    task = submitted()
    with pytest.raises(TaskInvariantError, match="snapshot differs"):
        replace(task, state=TaskStateV1.QUEUED)
    with pytest.raises(TaskInvariantError, match="cancellation flag"):
        replace(task, cancellation_requested=True)


def test_cancellation_flag_is_monotonic_and_bound_to_its_event() -> None:
    task = submitted().record(
        "CANCELLATION_REQUESTED",
        occurred_at_utc=STAMP,
        payload_digest=payload("cancel"),
        cancellation_requested=True,
    )
    assert task.cancellation_requested is True
    with pytest.raises(TaskInvariantError, match="monotonic flag"):
        task.record(
            "CANCELLATION_CLEARED",
            occurred_at_utc=STAMP,
            payload_digest=payload("clear"),
            cancellation_requested=False,
        )
