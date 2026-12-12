"""SQLite transaction, queue, cancellation, and verifier integration tests."""

from __future__ import annotations

import sqlite3
from dataclasses import replace

import pytest

from omega_engine_operating_system.adapters.rust_host.native_event_chain import NativeEventChainVerifier
from omega_engine_operating_system.adapters import (
    FixedFixtureVerifier,
    FixtureCheckoutLease,
    StaticFixtureCapabilities,
)
from omega_engine_operating_system.application import (
    BoundedTaskQueue,
    ExecutionDispositionV1,
    ExecutionResultV1,
    TaskService,
    TaskServiceError,
    TaskStoreError,
    VerificationResultV1,
)
from omega_engine_operating_system.domain import (
    ActionLimitsV1,
    CapabilityFacetV1,
    CapabilityRecordV1,
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    FacetStateV1,
    TaskAggregateV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    TaskStateV1,
    canonical_json,
    digest_payload,
)
from omega_engine_operating_system.infrastructure import SqliteTaskStore

DIGEST_A = "sha256:" + ("a" * 64)
DIGEST_B = "sha256:" + ("b" * 64)
DIGEST_C = "sha256:" + ("c" * 64)


class Clock:
    def __init__(self) -> None:
        self.tick = 0

    def __call__(self) -> str:
        self.tick += 1
        return f"2026-09-08T08:00:{self.tick:02d}.000000Z"


def capabilities() -> CapabilitySnapshotV1:
    observed = CapabilityFacetV1(FacetStateV1.OBSERVED_TRUE, DIGEST_A)
    unknown = CapabilityFacetV1(FacetStateV1.UNKNOWN, None)
    return CapabilitySnapshotV1(
        "snapshot-001",
        "2026-09-08T08:00:00.000000Z",
        (
            CapabilityRecordV1(
                "fixture.executor",
                "executor",
                observed,
                observed,
                observed,
                observed,
                unknown,
            ),
        ),
    )


def envelope(task_id: str = "task-001", key: str = "idem-001") -> TaskEnvelopeV1:
    return TaskEnvelopeV1(
        task_id=task_id,
        idempotency_key=key,
        task_family="code.review",
        repository="dbccpage/anomalonpy",
        repository_head_sha="1" * 40,
        encrypted_request_ref=EncryptedArtifactRefV1(
            DIGEST_A,
            DIGEST_C,
            "omega.oeos.prompt.v1",
            "fixture-protector.v1",
            12,
        ),
        requested_skills=("techne-github",),
        action_limits=ActionLimitsV1(False, 20, 600, 0),
        policy_digest=DIGEST_B,
    )


def encrypted_input_reference() -> EncryptedArtifactRefV1:
    return EncryptedArtifactRefV1(
        DIGEST_C,
        DIGEST_A,
        "omega.oeos.operator-input.v1",
        "fixture-protector.v1",
        7,
    )


class Executor:
    def __init__(self, disposition=ExecutionDispositionV1.SUCCEEDED) -> None:
        self.disposition = disposition
        self.calls = []
        self.on_execute = None

    def execute(self, task, cancellation):
        self.calls.append((task.state, cancellation.is_cancellation_requested()))
        if self.on_execute is not None:
            self.on_execute()
        return ExecutionResultV1(
            disposition=self.disposition,
            result_digest=DIGEST_A,
            route_plan_digest=DIGEST_B,
            inner_receipt_digests=(DIGEST_C,),
        )

    def diagnostic(self):
        return {"status": "HEALTHY", "fixture_only": True}


def verifier(accepted: bool = True) -> FixedFixtureVerifier:
    return FixedFixtureVerifier(
        VerificationResultV1(
            accepted=accepted,
            verifier_id="fixture-verifier",
            verifier_digest=DIGEST_B,
            evidence_digest=DIGEST_C,
            finding_codes=() if accepted else ("OUTPUT_MISMATCH",),
        )
    )


def service(store, *, capacity=4, executor=None, accepted=True, chain_verifier=None):
    queue = BoundedTaskQueue(capacity)
    runner = executor or Executor()
    value = TaskService(
        store=store,
        queue=queue,
        executor=runner,
        verifier=verifier(accepted),
        capabilities=StaticFixtureCapabilities(capabilities()),
        checkout_lease=FixtureCheckoutLease(),
        chain_verifier=chain_verifier or NativeEventChainVerifier(),
        clock=Clock(),
    )
    return value, queue, runner


class _RefusingChainVerifier:
    def __init__(self) -> None:
        self.calls: list[int] = []

    def verify(self, events):
        self.calls.append(len(events))
        raise TaskInvariantError("ILLEGAL_TASK_TRANSITION", "event transition is not allowed")


class _WrongStateChainVerifier:
    def verify(self, events):
        return TaskStateV1.FAILED


def test_terminal_save_is_replayed_by_the_native_chain_verifier() -> None:
    with SqliteTaskStore() as store:
        refusing = _RefusingChainVerifier()
        kernel, _, _ = service(store, capacity=1, chain_verifier=refusing)
        first = kernel.submit(envelope())
        assert first.state is TaskStateV1.QUEUED
        assert refusing.calls == []  # non-terminal saves are not replayed
        with pytest.raises(TaskServiceError) as refused:
            kernel.submit(envelope("task-002", "idem-002"))  # queue full -> REFUSED
        assert refused.value.code == "NATIVE_EVENT_CHAIN_REFUSED"
        assert "ILLEGAL_TASK_TRANSITION" in str(refused.value)
        assert refusing.calls == [2]
        assert store.load("task-002").state is TaskStateV1.SUBMITTED  # nothing terminal stored

    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, capacity=1, chain_verifier=_WrongStateChainVerifier())
        kernel.submit(envelope())
        with pytest.raises(TaskServiceError) as mismatch:
            kernel.submit(envelope("task-002", "idem-002"))
        assert mismatch.value.code == "NATIVE_EVENT_CHAIN_STATE_MISMATCH"


def test_submission_idempotency_and_queue_capacity_do_not_evict() -> None:
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(store, capacity=1)
        first = kernel.submit(envelope())
        assert first.state is TaskStateV1.QUEUED
        assert queue.snapshot() == ("task-001",)

        replay = kernel.submit(envelope())
        assert replay == first
        assert queue.snapshot() == ("task-001",)

        refused = kernel.submit(envelope("task-002", "idem-002"))
        assert refused.state is TaskStateV1.REFUSED
        assert queue.snapshot() == ("task-001",)
        assert refused.events[-1].event_type == "TASK_STATE_CHANGED"

        with pytest.raises(TaskStoreError) as conflict:
            kernel.submit(envelope("task-other", "idem-001"))
        assert conflict.value.code == "IDEMPOTENCY_CONFLICT"


def test_state_event_and_outbox_rollback_together_on_forced_failure() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        queued = kernel.submit(envelope())
        assert queued.version == 2
        store._conn.execute(
            """
            CREATE TRIGGER fixture_outbox_abort
            BEFORE INSERT ON oeos_outbox_v1
            WHEN NEW.event_sequence = 3
            BEGIN SELECT RAISE(ABORT, 'injected outbox failure'); END
            """
        )
        preflight = queued.transition(
            TaskStateV1.PREFLIGHT,
            occurred_at_utc="2026-09-08T08:01:00.000000Z",
            payload_digest=digest_payload("omega.oeos.test.v1", {"step": 3}),
        )
        with pytest.raises(TaskStoreError) as failure:
            store.save(preflight, expected_version=2)
        assert failure.value.code == "TASK_SAVE_FAILED"
        replay = store.load("task-001")
        assert replay is not None
        assert replay.state is TaskStateV1.QUEUED
        assert replay.version == 2
        assert len(store.events("task-001")) == 2
        assert len(store.pending_outbox()) == 2


def test_event_rows_are_database_enforced_append_only() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        kernel.submit(envelope())
        with pytest.raises(sqlite3.IntegrityError), store._conn:
            store._conn.execute(
                "UPDATE oeos_events_v1 SET event_json = '{}' WHERE task_id = ?",
                ("task-001",),
            )
        with pytest.raises(sqlite3.IntegrityError), store._conn:
            store._conn.execute(
                "DELETE FROM oeos_events_v1 WHERE task_id = ?", ("task-001",)
            )
        assert len(store.events("task-001")) == 2


def test_outbox_intent_is_immutable_and_delivery_is_one_way() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        kernel.submit(envelope())
        pending = store.pending_outbox()
        assert len(pending) == 2
        outbox_id = pending[0]["outbox_id"]
        with pytest.raises(sqlite3.IntegrityError), store._conn:
            store._conn.execute(
                "UPDATE oeos_outbox_v1 SET destination = 'elsewhere' WHERE outbox_id = ?",
                (outbox_id,),
            )
        with pytest.raises(sqlite3.IntegrityError), store._conn:
            store._conn.execute(
                "DELETE FROM oeos_outbox_v1 WHERE outbox_id = ?", (outbox_id,)
            )
        store.mark_outbox_delivered(outbox_id, "2026-09-08T08:05:00.000000Z")
        with pytest.raises(TaskStoreError) as replay:
            store.mark_outbox_delivered(outbox_id, "2026-09-08T08:06:00.000000Z")
        assert replay.value.code == "OUTBOX_NOT_PENDING"


def test_optimistic_version_and_event_prefix_prevent_forks() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        queued = kernel.submit(envelope())
        first = queued.transition(
            TaskStateV1.PREFLIGHT,
            occurred_at_utc="2026-09-08T08:01:00.000000Z",
            payload_digest=DIGEST_A,
        )
        store.save(first, expected_version=2)
        competing = queued.transition(
            TaskStateV1.CANCELLED,
            occurred_at_utc="2026-09-08T08:01:01.000000Z",
            payload_digest=DIGEST_B,
        )
        with pytest.raises(TaskStoreError) as conflict:
            store.save(competing, expected_version=2)
        assert conflict.value.code == "CONCURRENCY_CONFLICT"
        assert store.load("task-001").state is TaskStateV1.PREFLIGHT  # type: ignore[union-attr]


def test_restart_recovers_durable_queue_and_hash_chain(tmp_path) -> None:
    path = tmp_path / "oeos.sqlite3"
    with SqliteTaskStore(path) as first_store:
        first, _, _ = service(first_store)
        expected = first.submit(envelope())
    with SqliteTaskStore(path) as second_store:
        second, queue, _ = service(second_store)
        assert second.recover_queued() == ("task-001",)
        assert queue.snapshot() == ("task-001",)
        assert second.get("task-001") == expected
        assert second_store.diagnostic()["status"] == "HEALTHY"


def test_restart_closes_a_crash_left_submitted_row_without_duplicate_queueing() -> None:
    with SqliteTaskStore() as store:
        crash_left = TaskAggregateV1.submit(
            envelope(), capabilities(), "2026-09-08T08:00:00.000000Z"
        )
        stored, created = store.create(crash_left)
        assert created and stored.state is TaskStateV1.SUBMITTED
        kernel, queue, _ = service(store)
        assert kernel.recover_queued() == ("task-001",)
        assert queue.snapshot() == ("task-001",)
        assert store.load("task-001").state is TaskStateV1.QUEUED  # type: ignore[union-attr]
        assert kernel.recover_queued() == ()
        assert queue.snapshot() == ("task-001",)


def test_idempotent_resubmission_closes_a_crash_left_submitted_row() -> None:
    with SqliteTaskStore() as store:
        store.create(
            TaskAggregateV1.submit(
                envelope(), capabilities(), "2026-09-08T08:00:00.000000Z"
            )
        )
        kernel, queue, _ = service(store)
        replay = kernel.submit(envelope())
        assert replay.state is TaskStateV1.QUEUED
        assert queue.snapshot() == ("task-001",)


@pytest.mark.parametrize(
    "interrupted_state",
    [TaskStateV1.PREFLIGHT, TaskStateV1.RUNNING, TaskStateV1.VERIFYING],
)
def test_restart_marks_interrupted_execution_status_unknown(interrupted_state) -> None:
    with SqliteTaskStore() as store:
        task = TaskAggregateV1.submit(
            envelope(), capabilities(), "2026-09-08T08:00:00.000000Z"
        )
        store.create(task)
        for state in (
            TaskStateV1.QUEUED,
            TaskStateV1.PREFLIGHT,
            TaskStateV1.RUNNING,
            TaskStateV1.VERIFYING,
        ):
            updated = task.transition(
                state,
                occurred_at_utc="2026-09-08T08:00:01.000000Z",
                payload_digest=DIGEST_A,
            )
            store.save(updated, expected_version=task.version)
            task = updated
            if state is interrupted_state:
                break
        kernel, queue, _ = service(store)
        assert kernel.recover_queued() == ()
        recovered = store.load("task-001")
        assert recovered is not None
        assert recovered.state is TaskStateV1.STATUS_UNKNOWN
        assert recovered.events[-1].event_type == "TASK_STATE_CHANGED"
        assert queue.snapshot() == ()


def test_executor_success_requires_independent_verification() -> None:
    with SqliteTaskStore() as store:
        accepted, _, runner = service(store)
        accepted.submit(envelope())
        complete = accepted.run_next()
        assert complete is not None
        assert complete.state is TaskStateV1.COMPLETED
        states = [event.to_state for event in complete.events]
        assert states[-2:] == [TaskStateV1.VERIFYING, TaskStateV1.COMPLETED]
        assert runner.calls == [(TaskStateV1.RUNNING, False)]

    with SqliteTaskStore() as store:
        rejected, _, _ = service(store, accepted=False)
        rejected.submit(envelope())
        terminal = rejected.run_next()
        assert terminal is not None
        assert terminal.state is TaskStateV1.REFUSED
        assert terminal.events[-2].to_state is TaskStateV1.VERIFYING


@pytest.mark.parametrize(
    ("disposition", "state"),
    [
        (ExecutionDispositionV1.NEEDS_INPUT, TaskStateV1.NEEDS_INPUT),
        (ExecutionDispositionV1.REFUSED, TaskStateV1.REFUSED),
        (ExecutionDispositionV1.FAILED, TaskStateV1.FAILED),
        (ExecutionDispositionV1.STATUS_UNKNOWN, TaskStateV1.STATUS_UNKNOWN),
    ],
)
def test_executor_terminals_remain_distinct(disposition, state) -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(disposition))
        kernel.submit(envelope())
        result = kernel.run_next()
        assert result is not None and result.state is state


def test_input_requeues_and_queued_cancel_is_durable_and_idempotent() -> None:
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(
            store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT)
        )
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        rebound = kernel.provide_input("task-001", encrypted_input_reference())
        assert rebound.state is TaskStateV1.QUEUED
        assert queue.snapshot() == ("task-001",)
        cancelled = kernel.cancel("task-001")
        assert cancelled.state is TaskStateV1.CANCELLED
        assert queue.snapshot() == ()
        assert kernel.cancel("task-001") == cancelled


def test_running_cancellation_is_observed_cooperatively() -> None:
    with SqliteTaskStore() as store:
        runner = Executor()
        kernel, _, _ = service(store, executor=runner)
        runner.on_execute = lambda: kernel.cancel("task-001")
        kernel.submit(envelope())
        result = kernel.run_next()
        assert result is not None
        assert result.state is TaskStateV1.CANCELLED
        assert any(
            event.event_type == "CANCELLATION_REQUESTED" for event in result.events
        )


def test_operator_outcome_appends_evidence_without_mutating_terminal_state() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        kernel.submit(envelope())
        with pytest.raises(TaskServiceError) as premature:
            kernel.record_outcome("task-001", "HUMAN_ACCEPTED", DIGEST_C)
        assert premature.value.code == "TASK_NOT_TERMINAL"
        terminal = kernel.run_next()
        updated = kernel.record_outcome("task-001", "HUMAN_ACCEPTED", DIGEST_C)
        assert terminal is not None
        assert updated.state is terminal.state is TaskStateV1.COMPLETED
        assert updated.version == terminal.version + 1
        assert updated.events[-1].event_type == "OPERATOR_OUTCOME_RECORDED"


def test_malformed_executor_and_verifier_results_cannot_strand_false_success() -> None:
    class MalformedExecutor(Executor):
        def execute(self, task, cancellation):
            return {"status": "SUCCESS"}

    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=MalformedExecutor())
        kernel.submit(envelope())
        terminal = kernel.run_next()
        assert terminal is not None and terminal.state is TaskStateV1.FAILED

    class MalformedVerifier:
        def verify(self, task, result):
            return {"accepted": True}

        def diagnostic(self):
            return {"status": "HEALTHY"}

    with SqliteTaskStore() as store:
        runner = Executor()
        kernel = TaskService(
            store=store,
            queue=BoundedTaskQueue(4),
            executor=runner,
            verifier=MalformedVerifier(),
            capabilities=StaticFixtureCapabilities(capabilities()),
            checkout_lease=FixtureCheckoutLease(),
            chain_verifier=NativeEventChainVerifier(),
            clock=Clock(),
        )
        kernel.submit(envelope())
        terminal = kernel.run_next()
        assert terminal is not None
        assert terminal.state is TaskStateV1.STATUS_UNKNOWN
        assert TaskStateV1.COMPLETED not in [
            event.to_state for event in terminal.events
        ]


def test_input_and_outcome_require_exact_digest_metadata() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(
            store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT)
        )
        kernel.submit(envelope())
        kernel.run_next()
        with pytest.raises(TaskServiceError, match="MALFORMED_ENCRYPTED_INPUT_REF"):
            kernel.provide_input("task-001", "plaintext-input")
        with pytest.raises(TaskInvariantError, match="evidence_digest"):
            kernel.record_outcome("task-001", "HUMAN_REVIEWED", "plaintext-outcome")


def test_status_unknown_is_recoverable_by_requeue_or_cancellation() -> None:
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(
            store, executor=Executor(ExecutionDispositionV1.STATUS_UNKNOWN)
        )
        kernel.submit(envelope())
        unknown = kernel.run_next()
        assert unknown is not None and unknown.state is TaskStateV1.STATUS_UNKNOWN
        recovered = kernel.provide_input("task-001", encrypted_input_reference())
        assert recovered.state is TaskStateV1.QUEUED
        assert queue.snapshot() == ("task-001",)
        assert kernel.cancel("task-001").state is TaskStateV1.CANCELLED


def test_operator_input_survives_sqlite_reopen_and_reaches_resumed_executor(tmp_path):
    class InputExecutor(Executor):
        def __init__(self):
            super().__init__()
            self.inputs = []

        def execute(self, task, cancellation):
            reference = getattr(task, "encrypted_input_ref", None)
            self.inputs.append(reference)
            self.disposition = (
                ExecutionDispositionV1.NEEDS_INPUT
                if reference is None else ExecutionDispositionV1.SUCCEEDED
            )
            return super().execute(task, cancellation)

    db_path = tmp_path / "resume.sqlite3"
    reference = encrypted_input_reference()
    first_runner = InputExecutor()
    with SqliteTaskStore(db_path) as store:
        kernel, _, _ = service(store, executor=first_runner)
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        rebound = kernel.provide_input("task-001", reference)
        assert rebound.state is TaskStateV1.QUEUED

    resumed_runner = InputExecutor()
    with SqliteTaskStore(db_path) as store:
        kernel, _, _ = service(store, executor=resumed_runner)
        assert kernel.recover_queued() == ("task-001",)
        terminal = kernel.run_next()
        assert terminal is not None and terminal.state is TaskStateV1.COMPLETED
        assert first_runner.inputs == [None]
        assert resumed_runner.inputs == [reference]
        assert terminal.encrypted_input_ref == reference
        assert terminal.operator_input_version == rebound.version


@pytest.mark.parametrize("different", [False, True])
def test_operator_input_replay_cannot_replace_a_queued_reference(different):
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        kernel.run_next()
        reference = encrypted_input_reference()
        bound = kernel.provide_input("task-001", reference)
        replay = replace(reference, encrypted_envelope_digest=DIGEST_B) if different else reference
        with pytest.raises(TaskServiceError, match="TASK_NOT_WAITING_FOR_INPUT"):
            kernel.provide_input("task-001", replay)
        assert store.load("task-001") == bound
        assert queue.snapshot() == ("task-001",)


def test_competing_operator_inputs_use_existing_store_version_conflict(tmp_path):
    path = tmp_path / "conflict.sqlite3"
    with SqliteTaskStore(path) as first, SqliteTaskStore(path) as second:
        kernel, _, _ = service(first, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None
        other_waiting = second.load("task-001")
        assert other_waiting == waiting
        reference = encrypted_input_reference()
        other_ref = replace(reference, encrypted_envelope_digest=DIGEST_B)
        first_bound = waiting.transition(
            TaskStateV1.QUEUED, occurred_at_utc="2026-09-08T08:01:00.000000Z",
            event_type="OPERATOR_INPUT_BOUND", encrypted_input_ref=reference,
            payload_digest=digest_payload("omega.oeos.operator-input.v1", {"encrypted_input_ref": reference.to_canonical()}),
        )
        competing = other_waiting.transition(
            TaskStateV1.QUEUED, occurred_at_utc="2026-09-08T08:01:00.000000Z",
            event_type="OPERATOR_INPUT_BOUND", encrypted_input_ref=other_ref,
            payload_digest=digest_payload("omega.oeos.operator-input.v1", {"encrypted_input_ref": other_ref.to_canonical()}),
        )
        first.save(first_bound, expected_version=waiting.version)
        with pytest.raises(TaskStoreError, match="CONCURRENCY_CONFLICT"):
            second.save(competing, expected_version=waiting.version)
        assert second.load("task-001") == first_bound


def test_reference_cannot_be_substituted_without_its_input_event():
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        kernel.run_next()
        bound = kernel.provide_input("task-001", encrypted_input_reference())
        other = replace(encrypted_input_reference(), encrypted_envelope_digest=DIGEST_B)
        with pytest.raises(TaskInvariantError, match="OPERATOR_INPUT_BINDING_MISMATCH"):
            replace(bound, encrypted_input_ref=other)
        with pytest.raises(TaskInvariantError, match="INVALID_OPERATOR_INPUT"):
            replace(bound, encrypted_input_ref="plaintext")
        assert store.load("task-001") == bound


def test_stored_input_ref_tampering_refuses_on_load():
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        kernel.run_next()
        kernel.provide_input("task-001", encrypted_input_reference())
        other = replace(encrypted_input_reference(), encrypted_envelope_digest=DIGEST_B)
        with store._conn:
            store._conn.execute(
                "UPDATE oeos_tasks_v1 SET encrypted_input_ref_json = ? WHERE task_id = ?",
                (canonical_json(other.to_canonical()), "task-001"),
            )
        with pytest.raises(TaskStoreError, match="AGGREGATE_DECODE_FAILED"):
            store.load("task-001")


@pytest.mark.parametrize("had_input", [False, True])
def test_old_sqlite_snapshots_without_reference_metadata_remain_readable(tmp_path, had_input):
    path = tmp_path / "legacy.sqlite3"
    with SqliteTaskStore(path) as store:
        runner = Executor(ExecutionDispositionV1.NEEDS_INPUT if had_input else ExecutionDispositionV1.SUCCEEDED)
        kernel, _, _ = service(store, executor=runner)
        original = kernel.submit(envelope())
        if had_input:
            kernel.run_next()
            original = kernel.provide_input("task-001", encrypted_input_reference())
    # Recreate the former schema: old history had only the input payload digest.
    with sqlite3.connect(path) as conn:
        conn.execute("ALTER TABLE oeos_tasks_v1 DROP COLUMN encrypted_input_ref_json")
    with SqliteTaskStore(path) as store:
        loaded = store.load("task-001")
        assert loaded is not None and loaded.encrypted_input_ref is None
        assert loaded.events == original.events
        kernel, _, runner = service(store)
        assert kernel.recover_queued() == ("task-001",)
        result = kernel.run_next()
        assert result is not None
        if had_input:
            assert result.state is TaskStateV1.NEEDS_INPUT and runner.calls == []
            kernel.provide_input("task-001", encrypted_input_reference())
            result = kernel.run_next()
            assert result is not None and result.state is TaskStateV1.COMPLETED
        else:
            assert result.state is TaskStateV1.COMPLETED
        assert result.events[:original.version] == original.events


def test_input_snapshot_event_and_queue_roll_back_on_store_failure():
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None
        store._conn.execute(f"""
            CREATE TRIGGER refuse_input_outbox BEFORE INSERT ON oeos_outbox_v1
            WHEN NEW.event_sequence = {waiting.version + 1}
            BEGIN SELECT RAISE(ABORT, 'owned input rollback control'); END
        """)
        with pytest.raises(TaskStoreError, match="TASK_SAVE_FAILED"):
            kernel.provide_input("task-001", encrypted_input_reference())
        assert store.load("task-001") == waiting
        assert queue.snapshot() == ()


def test_later_input_request_retains_the_latest_reference_and_binding_version():
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        kernel.run_next()
        first = kernel.provide_input("task-001", encrypted_input_reference())
        waiting = kernel.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        latest_ref = replace(encrypted_input_reference(), encrypted_envelope_digest=DIGEST_B)
        latest = kernel.provide_input("task-001", latest_ref)
        assert latest.encrypted_input_ref == latest_ref
        assert latest.operator_input_version == latest.version > first.version
        assert store.load("task-001") == latest
