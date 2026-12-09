"""Real-repository tests for the one-writer checkout lease."""

from __future__ import annotations

import ast
import os
import subprocess
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.native_event_chain import NativeEventChainVerifier
from omega_engine_operating_system.adapters import (
    FixedFixtureVerifier,
    StaticFixtureCapabilities,
)
from omega_engine_operating_system.application import (
    BoundedTaskQueue,
    CheckoutLeaseEvidenceV1,
    CheckoutLeaseModeV1,
    CheckoutLeaseRefusal,
    ExecutionDispositionV1,
    ExecutionResultV1,
    TaskService,
    VerificationResultV1,
)
from omega_engine_operating_system.domain import (
    ActionLimitsV1,
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    TaskEnvelopeV1,
    TaskStateV1,
)
from omega_engine_operating_system.infrastructure import (
    CheckoutLeaseManager,
    SqliteTaskStore,
)
from omega_engine_operating_system.infrastructure import (
    checkout_lease as lease_module,
)

DIGEST_A = "sha256:" + ("a" * 64)
DIGEST_B = "sha256:" + ("b" * 64)
DIGEST_C = "sha256:" + ("c" * 64)


def git(root: Path, *arguments: str) -> str:
    completed = subprocess.run(
        ["git", "-C", str(root), *arguments],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    return completed.stdout.strip()


def repository(tmp_path: Path) -> tuple[Path, str]:
    root = tmp_path / "checkout"
    root.mkdir()
    git(root, "init", "-b", "main")
    git(root, "config", "user.email", "fixture@example.invalid")
    git(root, "config", "user.name", "OEOS Fixture")
    (root / ".gitignore").write_text("_intelligence/\n_ic/\n", encoding="utf-8")
    (root / "tracked.txt").write_text("baseline\n", encoding="utf-8")
    git(root, "add", ".gitignore", "tracked.txt")
    git(root, "commit", "-m", "fixture baseline")
    git(root, "remote", "add", "origin", "https://github.com/dbccpage/fixture.git")
    return root, git(root, "rev-parse", "HEAD")


def envelope(root: Path, head: str, *, mutating: bool) -> TaskEnvelopeV1:
    del root
    return TaskEnvelopeV1(
        task_id="lease-task-001",
        idempotency_key="lease-idem-001",
        task_family="code.change" if mutating else "code.review",
        repository="dbccpage/fixture",
        repository_head_sha=head,
        encrypted_request_ref=EncryptedArtifactRefV1(
            DIGEST_A,
            DIGEST_C,
            "omega.oeos.prompt.v1",
            "fixture-protector.v1",
            12,
        ),
        requested_skills=(),
        action_limits=ActionLimitsV1(mutating, 20, 600, 0),
        policy_digest=DIGEST_B,
    )


def manager(root: Path, *, timeout: float = 0.0) -> CheckoutLeaseManager:
    return CheckoutLeaseManager(
        root,
        state_root=root / "intelligence_community" / "odni" / "oeos_control",
        timeout_seconds=timeout,
    )


def test_mutation_lease_binds_clean_identity_head_and_excludes_a_competitor(
    tmp_path,
) -> None:
    root, head = repository(tmp_path)
    request = envelope(root, head, mutating=True)
    first = manager(root)
    second = manager(root)

    stream = first._acquire_stream()
    try:
        assert first._git("status", "--porcelain=v1", "--untracked-files=all") == ""
    finally:
        first._unlock(stream)
        stream.close()

    with first.claim(request) as guard:
        assert guard.evidence.mode is CheckoutLeaseModeV1.MUTATION_EXCLUSIVE
        assert guard.evidence.claimed is True
        guard.assert_held()
        with pytest.raises(CheckoutLeaseRefusal) as busy:
            with second.claim(request):
                pass
        assert busy.value.code == "CHECKOUT_LEASE_BUSY"

    with second.claim(request) as reacquired:
        reacquired.assert_held()


def test_dirty_or_wrong_head_mutation_refuses_but_read_only_is_a_nonclaim(
    tmp_path,
) -> None:
    root, head = repository(tmp_path)
    (root / "tracked.txt").write_text("operator change\n", encoding="utf-8")

    with pytest.raises(CheckoutLeaseRefusal) as dirty:
        with manager(root).claim(envelope(root, head, mutating=True)):
            pass
    assert dirty.value.code == "CHECKOUT_DIRTY"

    with manager(root).claim(envelope(root, head, mutating=False)) as readonly:
        assert readonly.evidence.mode is CheckoutLeaseModeV1.READ_ONLY_NONCLAIM
        assert readonly.evidence.claimed is False
        readonly.assert_held()

    with pytest.raises(CheckoutLeaseRefusal) as changed:
        with manager(root).claim(envelope(root, "f" * 40, mutating=True)):
            pass
    assert changed.value.code == "CHECKOUT_HEAD_MISMATCH"


def test_missing_git_and_nonignored_state_root_fail_closed(tmp_path) -> None:
    root, head = repository(tmp_path)
    request = envelope(root, head, mutating=True)
    unavailable = CheckoutLeaseManager(
        root,
        state_root=root / "intelligence_community" / "odni" / "oeos_control",
        git_executable="oeos-git-does-not-exist",
    )
    with pytest.raises(CheckoutLeaseRefusal) as missing:
        with unavailable.claim(request):
            pass
    assert missing.value.code == "GIT_MEASUREMENT_UNAVAILABLE"

    (root / ".gitignore").write_text("", encoding="utf-8")
    git(root, "add", ".gitignore")
    git(root, "commit", "-m", "remove ignore")
    current = git(root, "rev-parse", "HEAD")
    with pytest.raises(CheckoutLeaseRefusal) as ignored:
        with manager(root).claim(envelope(root, current, mutating=True)):
            pass
    assert ignored.value.code == "GIT_MEASUREMENT_FAILED"


def test_head_change_between_measurement_and_lock_is_refused_and_released(
    tmp_path, monkeypatch
) -> None:
    root, head = repository(tmp_path)
    lease = manager(root)
    original_acquire = lease._acquire_stream

    def acquire_then_advance():
        stream = original_acquire()
        (root / "tracked.txt").write_text("advanced\n", encoding="utf-8")
        git(root, "add", "tracked.txt")
        git(root, "commit", "-m", "advance during preflight")
        return stream

    monkeypatch.setattr(lease, "_acquire_stream", acquire_then_advance)
    with pytest.raises(CheckoutLeaseRefusal) as changed:
        with lease.claim(envelope(root, head, mutating=True)):
            pass
    assert changed.value.code == "CHECKOUT_HEAD_MISMATCH"

    current = git(root, "rev-parse", "HEAD")
    with manager(root).claim(envelope(root, current, mutating=True)) as recovered:
        recovered.assert_held()


def test_task_service_holds_writer_lease_through_executor_and_verifier(
    tmp_path,
) -> None:
    root, head = repository(tmp_path)
    primary = manager(root)
    contender = manager(root)
    request = envelope(root, head, mutating=True)
    observations: list[str] = []

    def observe_contention(stage: str) -> None:
        with pytest.raises(CheckoutLeaseRefusal) as busy:
            with contender.claim(request):
                pass
        assert busy.value.code == "CHECKOUT_LEASE_BUSY"
        observations.append(stage)

    class Executor:
        def execute(self, task, cancellation):
            del task, cancellation
            observe_contention("executor")
            return ExecutionResultV1(ExecutionDispositionV1.SUCCEEDED, DIGEST_A, DIGEST_B)

        def diagnostic(self):
            return {"status": "HEALTHY"}

    class Verifier:
        def verify(self, task, result):
            del task, result
            observe_contention("verifier")
            return VerificationResultV1(True, "fixture-verifier", DIGEST_B, DIGEST_C)

        def diagnostic(self):
            return {"status": "HEALTHY"}

    with SqliteTaskStore() as store:
        service = TaskService(
            store=store,
            queue=BoundedTaskQueue(2),
            executor=Executor(),
            verifier=Verifier(),
            capabilities=StaticFixtureCapabilities(
                CapabilitySnapshotV1("lease-snapshot", "2026-09-08T08:00:00.000000Z", ())
            ),
            checkout_lease=primary,
            chain_verifier=NativeEventChainVerifier(),
            clock=lambda: "2026-09-08T08:00:00.000000Z",
        )
        service.submit(request)
        completed = service.run_next()
        assert completed is not None
        assert completed.state is TaskStateV1.COMPLETED
        assert observations == ["executor", "verifier"]
        assert service.doctor()["components"]["checkout_lease"]["mode"] == ("single-writer")

    with contender.claim(request) as released:
        released.assert_held()


def test_service_refuses_dirty_before_dispatch_and_lost_lease_becomes_unknown(
    tmp_path,
) -> None:
    root, head = repository(tmp_path)

    class CountingExecutor:
        def __init__(self) -> None:
            self.calls = 0

        def execute(self, task, cancellation):
            del task, cancellation
            self.calls += 1
            return ExecutionResultV1(ExecutionDispositionV1.SUCCEEDED, DIGEST_A, DIGEST_B)

        def diagnostic(self):
            return {"status": "HEALTHY"}

    runner = CountingExecutor()
    (root / "tracked.txt").write_text("dirty\n", encoding="utf-8")
    with SqliteTaskStore() as store:
        kernel = TaskService(
            store=store,
            queue=BoundedTaskQueue(2),
            executor=runner,
            verifier=FixedFixtureVerifier(
                VerificationResultV1(True, "fixture-verifier", DIGEST_B, DIGEST_C)
            ),
            capabilities=StaticFixtureCapabilities(
                CapabilitySnapshotV1("lease-snapshot", "2026-09-08T08:00:00.000000Z", ())
            ),
            checkout_lease=manager(root),
            chain_verifier=NativeEventChainVerifier(),
            clock=lambda: "2026-09-08T08:00:00.000000Z",
        )
        kernel.submit(envelope(root, head, mutating=True))
        refused = kernel.run_next()
        assert refused is not None and refused.state is TaskStateV1.REFUSED
        assert runner.calls == 0

    evidence = CheckoutLeaseEvidenceV1(
        CheckoutLeaseModeV1.MUTATION_EXCLUSIVE,
        True,
        "dbccpage/fixture",
        head,
        DIGEST_A,
    )

    class UnstableGuard:
        checks = 0

        @property
        def evidence(self):
            return evidence

        def assert_held(self):
            self.checks += 1
            if self.checks == 2:
                raise CheckoutLeaseRefusal(
                    "CHECKOUT_LEASE_LOST", "fixture loses the lease before commit"
                )

    class UnstableLease:
        @contextmanager
        def claim(self, request) -> Iterator[UnstableGuard]:
            del request
            yield UnstableGuard()

        def diagnostic(self):
            return {"fixture_only": True, "status": "DEGRADED"}

    with SqliteTaskStore() as store:
        kernel = TaskService(
            store=store,
            queue=BoundedTaskQueue(2),
            executor=CountingExecutor(),
            verifier=FixedFixtureVerifier(
                VerificationResultV1(True, "fixture-verifier", DIGEST_B, DIGEST_C)
            ),
            capabilities=StaticFixtureCapabilities(
                CapabilitySnapshotV1("lease-snapshot", "2026-09-08T08:00:00.000000Z", ())
            ),
            checkout_lease=UnstableLease(),
            chain_verifier=NativeEventChainVerifier(),
            clock=lambda: "2026-09-08T08:00:00.000000Z",
        )
        kernel.submit(envelope(root, head, mutating=True))
        unknown = kernel.run_next()
        assert unknown is not None and unknown.state is TaskStateV1.STATUS_UNKNOWN


def test_checkout_adapter_has_only_read_only_git_measurements_and_shell_false() -> None:
    assert lease_module._ALLOWED_GIT_OPERATIONS == {
        "check-ignore",
        "remote",
        "rev-parse",
        "status",
    }
    forbidden = {
        "add",
        "checkout",
        "clean",
        "commit",
        "merge",
        "rebase",
        "reset",
        "stash",
        "switch",
        "worktree",
    }
    assert lease_module._ALLOWED_GIT_OPERATIONS.isdisjoint(forbidden)

    path = Path(lease_module.__file__)
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    calls = [
        node
        for node in ast.walk(tree)
        if isinstance(node, ast.Call)
        and isinstance(node.func, ast.Attribute)
        and node.func.attr == "run"
    ]
    assert len(calls) == 1
    keywords = {item.arg: item.value for item in calls[0].keywords}
    assert isinstance(keywords["shell"], ast.Constant)
    assert keywords["shell"].value is False
    assert isinstance(keywords["stdin"], ast.Attribute)


def _directory_link(link: Path, target: Path) -> None:
    if os.name == "nt":
        subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(link), str(target)],
            check=True,
            capture_output=True,
            text=True,
        )
        assert link.is_junction()
    else:
        link.symlink_to(target, target_is_directory=True)
        assert link.is_symlink()


def _remove_directory_link(link: Path) -> None:
    if os.name == "nt":
        link.rmdir()
    else:
        link.unlink()


def test_ancestor_junction_refuses_before_creating_any_outside_lease_bytes(
    tmp_path: Path,
) -> None:
    root, head = repository(tmp_path)
    outside = tmp_path / "outside"
    outside.mkdir()
    sentinel = b"outside custody\r\n\x00"
    (outside / "sentinel.bin").write_bytes(sentinel)
    link = root / "intelligence_community"
    _directory_link(link, outside)
    try:
        with pytest.raises(CheckoutLeaseRefusal) as refused:
            with manager(root).claim(envelope(root, head, mutating=True)):
                pass
        assert refused.value.code == "CHECKOUT_LEASE_REPARSE_REFUSED"
        assert {
            p.relative_to(outside).as_posix(): p.read_bytes()
            for p in outside.rglob("*")
            if p.is_file()
        } == {"sentinel.bin": sentinel}
        assert tuple(p.name for p in outside.iterdir()) == ("sentinel.bin",)
    finally:
        _remove_directory_link(link)


def canonical_manager(root: Path) -> CheckoutLeaseManager:
    return CheckoutLeaseManager(root, state_root=root / "intelligence_community/odni/oeos_control")


def test_migration_claim_preserves_dirty_bytes_and_remains_exclusive(tmp_path: Path) -> None:
    root, head = repository(tmp_path)
    dirty = b"operator bytes\r\n\x00"
    (root / "tracked.txt").write_bytes(dirty)
    (root / "untracked.bin").write_bytes(b"untracked")
    primary = manager(root)
    with primary.claim_migration("dbccpage/fixture", head) as guard:
        assert guard.evidence.mode is CheckoutLeaseModeV1.MUTATION_EXCLUSIVE
        assert guard.evidence.claimed is True
        assert guard.evidence.repository_head_sha == head
        guard.assert_held()
        with pytest.raises(CheckoutLeaseRefusal) as busy:
            with canonical_manager(root).claim_migration("dbccpage/fixture", head):
                pass
        assert busy.value.code == "CHECKOUT_LEASE_BUSY"
        assert (root / "tracked.txt").read_bytes() == dirty
        assert (root / "untracked.bin").read_bytes() == b"untracked"
    with pytest.raises(CheckoutLeaseRefusal) as lost:
        guard.assert_held()
    assert lost.value.code == "CHECKOUT_LEASE_LOST"
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        with primary.claim(envelope(root, head, mutating=True)):
            pass
    assert refused.value.code == "CHECKOUT_DIRTY"
    with canonical_manager(root).claim_migration("dbccpage/fixture", head) as recovered:
        recovered.assert_held()
    assert (root / "intelligence_community/odni/migration/checkout-writer.lock").is_file()
    assert not (root / "_intelligence").exists()
    assert not (root / "intelligence_community/odni/oeos_control/checkout-writer.lock").exists()


@pytest.mark.parametrize("first_migration", [False, True])
@pytest.mark.parametrize("second_migration", [False, True])
def test_canonical_task_and_migration_claims_share_one_os_lock(
    tmp_path: Path,
    first_migration: bool,
    second_migration: bool,
) -> None:
    root, head = repository(tmp_path)
    first, second = manager(root), canonical_manager(root)
    request = envelope(root, head, mutating=True)
    context = (
        first.claim_migration("dbccpage/fixture", head) if first_migration else first.claim(request)
    )
    with context as guard:
        guard.assert_held()
        contender = (
            second.claim_migration("dbccpage/fixture", head)
            if second_migration
            else second.claim(request)
        )
        with pytest.raises(CheckoutLeaseRefusal) as busy:
            with contender:
                pass
        assert busy.value.code == "CHECKOUT_LEASE_BUSY"
    with second.claim(request) as recovered:
        recovered.assert_held()
        assert recovered.evidence == guard.evidence
    assert (root / "intelligence_community/odni/migration/checkout-writer.lock").is_file()
    assert not (root / "_intelligence").exists()


def test_manager_refuses_legacy_active_state_root(tmp_path: Path) -> None:
    root, _ = repository(tmp_path)
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        CheckoutLeaseManager(root, state_root=root / "_intelligence/_oeos")
    assert refused.value.code == "INVALID_OEOS_STATE_ROOT"
    assert not (root / "_intelligence").exists()
    assert not (root / "intelligence_community").exists()


@pytest.mark.parametrize("migration", [False, True])
def test_active_control_lock_preserves_both_historical_payload_lock_bytes(
    tmp_path: Path, migration: bool
) -> None:
    root, head = repository(tmp_path)
    legacy = root / "_intelligence/_oeos/checkout-writer.lock"
    payload = root / "intelligence_community/odni/oeos_control/checkout-writer.lock"
    witnesses = ((legacy, b"legacy lock\r\n\x00"), (payload, b"migrated lock\r\n\x00"))
    for path, raw in witnesses:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    lease = manager(root)
    context = (
        lease.claim_migration("dbccpage/fixture", head)
        if migration
        else lease.claim(envelope(root, head, mutating=True))
    )
    with context as guard:
        guard.assert_held()
        assert (root / "intelligence_community/odni/migration/checkout-writer.lock").is_file()
        assert all(path.read_bytes() == raw for path, raw in witnesses)
    assert (root / "intelligence_community/odni/migration/checkout-writer.lock").read_bytes() == b"\x00"
    assert all(path.read_bytes() == raw for path, raw in witnesses)


@pytest.mark.parametrize(
    "identity,code",
    [
        ("wrong-repository", "CHECKOUT_IDENTITY_MISMATCH"),
        ("wrong-head", "CHECKOUT_HEAD_MISMATCH"),
    ],
)
def test_migration_snapshot_mismatch_refuses_before_creating_lock(
    tmp_path: Path,
    identity: str,
    code: str,
) -> None:
    root, head = repository(tmp_path)
    repository_name = "dbccpage/other" if identity == "wrong-repository" else "dbccpage/fixture"
    requested_head = "f" * 40 if identity == "wrong-head" else head
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        with manager(root).claim_migration(repository_name, requested_head):
            pass
    assert refused.value.code == code
    assert not (root / "_intelligence").exists()
    assert not (root / "intelligence_community").exists()


@pytest.mark.parametrize(
    "repository_name,head",
    [
        (None, "a" * 40),
        ("", "a" * 40),
        ("dbccpage/fixture", None),
        ("dbccpage/fixture", "HEAD"),
        ("dbccpage/fixture", "A" * 40),
        ("dbccpage/fixture", True),
    ],
)
def test_migration_snapshot_arguments_have_deliberate_typed_refusal(
    tmp_path: Path,
    repository_name,
    head,
) -> None:
    root, _ = repository(tmp_path)
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        with manager(root).claim_migration(repository_name, head):
            pass
    assert refused.value.code == "INVALID_MIGRATION_SNAPSHOT"
    assert not (root / "_intelligence").exists()


def test_migration_remeasures_head_under_lock_and_releases_after_refusal(
    tmp_path: Path,
    monkeypatch,
) -> None:
    root, head = repository(tmp_path)
    lease = manager(root)
    acquire = lease._acquire_stream

    def acquire_then_advance():
        stream = acquire()
        (root / "tracked.txt").write_bytes(b"advanced\n")
        git(root, "add", "tracked.txt")
        git(root, "commit", "-m", "advance while acquiring migration lock")
        return stream

    monkeypatch.setattr(lease, "_acquire_stream", acquire_then_advance)
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        with lease.claim_migration("dbccpage/fixture", head):
            pass
    assert refused.value.code == "CHECKOUT_HEAD_MISMATCH"
    with canonical_manager(root).claim_migration(
        "dbccpage/fixture", git(root, "rev-parse", "HEAD")
    ) as recovered:
        recovered.assert_held()


@pytest.mark.parametrize(
    "relative",
    [
        "intelligence_community",
        "intelligence_community/odni",
        "intelligence_community/odni/oeos_control",
        "intelligence_community/odni/migration",
        "intelligence_community/odni/migration/checkout-writer.lock",
    ],
)
def test_canonical_state_junction_refuses_before_any_lease_or_outside_write(
    tmp_path: Path,
    relative: str,
) -> None:
    root, head = repository(tmp_path)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "sentinel.bin").write_bytes(b"unchanged")
    link = root / relative
    link.parent.mkdir(parents=True, exist_ok=True)
    _directory_link(link, outside)
    try:
        with pytest.raises(CheckoutLeaseRefusal) as refused:
            with canonical_manager(root).claim_migration("dbccpage/fixture", head):
                pass
        assert refused.value.code == "CHECKOUT_LEASE_REPARSE_REFUSED"
        assert tuple(p.name for p in outside.iterdir()) == ("sentinel.bin",)
        assert (outside / "sentinel.bin").read_bytes() == b"unchanged"
        assert not (root / "_intelligence").exists()
    finally:
        _remove_directory_link(link)


def test_held_guard_refuses_state_ancestor_transplant_with_distinct_control_lock(
    tmp_path: Path,
) -> None:
    root, head = repository(tmp_path)
    current = canonical_manager(root)
    parent = current.state_root
    parent.mkdir(parents=True)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "sentinel.bin").write_bytes(b"unchanged")
    with current.claim_migration("dbccpage/fixture", head) as guard:
        guard.assert_held()
        parent.rmdir()
        _directory_link(parent, outside)
        try:
            with pytest.raises(CheckoutLeaseRefusal) as lost:
                guard.assert_held()
            assert lost.value.code == "CHECKOUT_LEASE_LOST"
            assert tuple(p.name for p in outside.iterdir()) == ("sentinel.bin",)
            assert (outside / "sentinel.bin").read_bytes() == b"unchanged"
        finally:
            _remove_directory_link(parent)
            parent.mkdir()
    with current.claim_migration("dbccpage/fixture", head) as recovered:
        recovered.assert_held()


@pytest.mark.parametrize("boundary", ["configuration", "task", "migration"])
def test_ignored_control_lock_does_not_authorize_unignored_private_state(
    tmp_path: Path, boundary: str
) -> None:
    root, _ = repository(tmp_path)
    (root / ".gitignore").write_text("intelligence_community/odni/migration/\n", encoding="utf-8")
    git(root, "add", ".gitignore")
    git(root, "commit", "-m", "ignore control lock only")
    head = git(root, "rev-parse", "HEAD")
    lease = manager(root)
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        if boundary == "configuration":
            lease.verify_configuration()
        elif boundary == "task":
            with lease.claim(envelope(root, head, mutating=True)):
                pass
        else:
            with lease.claim_migration("dbccpage/fixture", head):
                pass
    assert refused.value.code == "GIT_MEASUREMENT_FAILED"
    assert not (root / "intelligence_community").exists()
