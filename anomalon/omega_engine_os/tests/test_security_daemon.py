"""Live-loopback, owner-only-state, and composition-root security tests."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener

import pytest

from omega_engine_operating_system.adapters.rust_host.native_event_chain import NativeEventChainVerifier
from omega_engine_operating_system.adapters import (
    FixedFixtureVerifier,
    FixtureCheckoutLease,
    StaticFixtureCapabilities,
)
from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import IcMigration
from omega_engine_operating_system.adapters.security import (
    FixtureOnlyAeadProtector,
    WindowsDpapiKeyProtector,
)
from omega_engine_operating_system.application import (
    BoundedTaskQueue,
    ExecutionDispositionV1,
    ExecutionResultV1,
    SecurityPortError,
    TaskService,
    VerificationResultV1,
)
from omega_engine_operating_system.composition import compose_live_security
from omega_engine_operating_system.domain import CapabilitySnapshotV1
from omega_engine_operating_system.entrypoints import LocalOeosDaemon
from omega_engine_operating_system.infrastructure import (
    CheckoutLeaseManager,
    SqliteTaskStore,
)
from omega_engine_operating_system.infrastructure.windows_acl import (
    protect_owner_only,
    verify_owner_only,
)

DIGEST_A = "sha256:" + ("a" * 64)
DIGEST_B = "sha256:" + ("b" * 64)


class Executor:
    def execute(self, task, cancellation):
        del task, cancellation
        return ExecutionResultV1(ExecutionDispositionV1.SUCCEEDED, DIGEST_A, DIGEST_B)

    def diagnostic(self):
        return {"fixture_only": True, "status": "HEALTHY"}


def service(store: SqliteTaskStore, lease) -> TaskService:
    return TaskService(
        store=store,
        queue=BoundedTaskQueue(2),
        executor=Executor(),
        verifier=FixedFixtureVerifier(
            VerificationResultV1(True, "fixture-verifier", DIGEST_A, DIGEST_B)
        ),
        capabilities=StaticFixtureCapabilities(
            CapabilitySnapshotV1("daemon-snapshot", "2026-09-08T08:00:00.000000Z", ())
        ),
        checkout_lease=lease,
        chain_verifier=NativeEventChainVerifier(),
        clock=lambda: "2026-09-08T08:00:00.000000Z",
    )


def fetch(port: int, token: str | None) -> tuple[int, dict[str, object]]:
    headers = {} if token is None else {"Authorization": f"Bearer {token}"}
    request = Request(f"http://127.0.0.1:{port}/v1/doctor", headers=headers)
    opener = build_opener(ProxyHandler({}))
    try:
        with opener.open(request, timeout=5) as response:
            return response.status, json.loads(response.read())
    except HTTPError as exc:
        return exc.code, json.loads(exc.read())


@pytest.mark.skipif(sys.platform != "win32", reason="live DACL evidence is Windows-bound")
def test_random_loopback_daemon_auth_state_acl_rotation_and_bounded_stop(
    tmp_path,
) -> None:
    root = tmp_path / "checkout"
    root.mkdir()
    subprocess.run(
        ["git", "-C", str(root), "init", "-b", "main"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    (root / ".gitignore").write_text("intelligence_community/\n", encoding="utf-8")
    state_root = root / "intelligence_community" / "odni" / "oeos_control"
    state_path = state_root / "daemon-state.json"
    lease = CheckoutLeaseManager(root, state_root=state_root)
    with SqliteTaskStore() as store:
        with pytest.raises(SecurityPortError) as fixture_lease:
            LocalOeosDaemon(service(store, FixtureCheckoutLease()), state_path=state_path)
        assert fixture_lease.value.code == "LIVE_CHECKOUT_LEASE_REQUIRED"
        daemon = LocalOeosDaemon(service(store, lease), state_path=state_path)
        first = daemon.start()
        first_token = first.bearer_token
        try:
            assert first.host == "127.0.0.1"
            assert 1 <= first.port <= 65535
            assert len(first_token) >= 64
            assert first_token not in repr(first)
            assert fetch(first.port, None)[0] == 401
            assert fetch(first.port, "w" * 64)[0] == 401
            accepted_status, accepted = fetch(first.port, first_token)
            assert accepted_status == 200
            assert accepted["status"] == "HEALTHY"

            state_raw = state_path.read_bytes()
            state = json.loads(state_raw)
            assert first_token.encode() not in state_raw
            assert state == {
                "authority_effect": "None",
                "host": "127.0.0.1",
                "pid": os.getpid(),
                "port": first.port,
                "schema": "omega.oeos.daemon-state.v1",
                "started_at_utc": first.started_at_utc,
                "token_digest": "sha256:" + hashlib.sha256(first_token.encode()).hexdigest(),
            }
            assert verify_owner_only(state_path).ace_count == 1
            with pytest.raises(SecurityPortError) as collision:
                daemon.start()
            assert collision.value.code == "DAEMON_STATE_ALREADY_EXISTS"
        finally:
            first.stop(timeout_seconds=5)
        assert not state_path.exists()

        second = daemon.start()
        try:
            assert second.bearer_token != first_token
            assert second.token_digest != first.token_digest
            assert fetch(second.port, second.bearer_token)[0] == 200
        finally:
            second.stop(timeout_seconds=5)
        assert not state_path.exists()


@pytest.mark.skipif(sys.platform != "win32", reason="live DACL evidence is Windows-bound")
def test_owner_only_acl_replay_rejects_an_inherited_descriptor(tmp_path) -> None:
    path = tmp_path / "daemon-state.json"
    path.write_text("{}", encoding="utf-8")
    evidence = protect_owner_only(path)
    assert evidence.protected is True
    assert evidence.ace_count == 1
    assert verify_owner_only(path) == evidence

    inherited = tmp_path / "not-protected.json"
    inherited.write_text("{}", encoding="utf-8")
    with pytest.raises(SecurityPortError) as refusal:
        verify_owner_only(inherited)
    assert refusal.value.code == "WINDOWS_ACL_REPLAY_MISMATCH"


@pytest.mark.skipif(sys.platform != "win32", reason="live DPAPI composition is Windows-bound")
def test_live_composition_requires_dpapi_and_exact_ignored_state_root(tmp_path) -> None:
    root = tmp_path / "checkout"
    root.mkdir()
    subprocess.run(
        ["git", "-C", str(root), "init", "-b", "main"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    (root / ".gitignore").write_text("intelligence_community/\n", encoding="utf-8")

    with pytest.raises(SecurityPortError) as fixture:
        compose_live_security(root, protector=FixtureOnlyAeadProtector(b"k" * 32))
    assert fixture.value.code == "LIVE_PROTECTOR_REQUIRED"

    boundary = compose_live_security(root, protector=WindowsDpapiKeyProtector())
    expected = root / "intelligence_community" / "odni" / "oeos_control"
    assert boundary.artifact_store.root == expected / "artifacts"
    assert boundary.state_path == expected / "daemon-state.json"
    assert boundary.checkout_lease.fixture_only is False
    assert boundary.authority_effect == "None"


def migration_repository(tmp_path: Path) -> tuple[Path, str]:
    root = tmp_path / "checkout"
    root.mkdir()

    def git(*arguments: str) -> str:
        return subprocess.run(
            ["git", "-C", str(root), *arguments],
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        ).stdout.strip()

    git("init", "-b", "main")
    git("config", "user.email", "fixture@example.invalid")
    git("config", "user.name", "OEOS Fixture")
    (root / ".gitignore").write_text("_intelligence/\n_ic/\n", encoding="utf-8")
    git("add", ".gitignore")
    git("commit", "-m", "migration fixture")
    git("remote", "add", "origin", "https://github.com/dbccpage/fixture.git")
    source = root / "_intelligence/_woland/receipt.bin"
    source.parent.mkdir(parents=True)
    source.write_bytes(b"retained receipt\r\n\x00")
    return root, git("rev-parse", "HEAD")


def test_live_security_defaults_canonical_and_retains_real_migration_replay(tmp_path: Path) -> None:
    root, head = migration_repository(tmp_path)
    protector = WindowsDpapiKeyProtector()
    initial = compose_live_security(root, protector=protector)
    assert initial.state_path == root / "intelligence_community/odni/oeos_control/daemon-state.json"
    migrator = IcMigration(root, initial.checkout_lease)
    inventory = migrator.plan("dbccpage/fixture", head, quiesced=True)
    activated = migrator.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert activated.state == "ACTIVATED"
    current = compose_live_security(root, protector=protector)
    expected = root / "intelligence_community/odni/oeos_control"
    assert current.state_path == expected / "daemon-state.json"
    assert current.artifact_store.root == expected / "artifacts"
    assert current.checkout_lease.state_root == expected
    assert (root / "_intelligence/_woland/receipt.bin").read_bytes() == b"retained receipt\r\n\x00"
    assert (root / "intelligence_community/woland/receipt.bin").read_bytes() == b"retained receipt\r\n\x00"


def test_daemon_accepts_exact_canonical_state_and_refuses_another_root(
    tmp_path: Path,
) -> None:
    root, _ = migration_repository(tmp_path)
    state_root = root / "intelligence_community/odni/oeos_control"
    lease = CheckoutLeaseManager(root, state_root=state_root)
    with SqliteTaskStore() as store:
        kernel = service(store, lease)
        daemon = LocalOeosDaemon(kernel, state_path=state_root / "daemon-state.json")
        assert daemon._state_path == state_root / "daemon-state.json"
        with pytest.raises(SecurityPortError) as refused:
            LocalOeosDaemon(kernel, state_path=root / "_intelligence/_oeos/daemon-state.json")
        assert refused.value.code == "DAEMON_STATE_ROOT_MISMATCH"
        value = {"authority_effect": "None", "fixture": "state write only"}
        digest = daemon._write_state(value)
        raw = daemon._state_path.read_bytes()
        assert json.loads(raw) == value
        assert digest == "sha256:" + hashlib.sha256(raw).hexdigest()
        assert verify_owner_only(daemon._state_path).protected is True


def test_daemon_rechecks_all_ancestors_before_creating_canonical_state(
    tmp_path: Path,
) -> None:
    root, _ = migration_repository(tmp_path)
    state_root = root / "intelligence_community/odni/oeos_control"
    lease = CheckoutLeaseManager(root, state_root=state_root)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "sentinel.bin").write_bytes(b"unchanged")
    with SqliteTaskStore() as store:
        daemon = LocalOeosDaemon(service(store, lease), state_path=state_root / "daemon-state.json")
        link = root / "intelligence_community"
        if os.name == "nt":
            subprocess.run(
                ["cmd", "/c", "mklink", "/J", str(link), str(outside)],
                check=True,
                capture_output=True,
                text=True,
            )
            assert link.is_junction()
        else:
            link.symlink_to(outside, target_is_directory=True)
            assert link.is_symlink()
        try:
            with pytest.raises(SecurityPortError) as refused:
                daemon._write_state({"fixture": "must refuse before mkdir"})
            assert refused.value.code == "DAEMON_STATE_REPARSE_REFUSED"
            assert tuple(p.name for p in outside.iterdir()) == ("sentinel.bin",)
            assert (outside / "sentinel.bin").read_bytes() == b"unchanged"
        finally:
            if os.name == "nt":
                link.rmdir()
            else:
                link.unlink()


def test_daemon_stop_refuses_identical_state_transplanted_through_ancestor_junction(
    tmp_path: Path,
) -> None:
    root, _ = migration_repository(tmp_path)
    state_root = root / "intelligence_community/odni/oeos_control"
    lease = CheckoutLeaseManager(root, state_root=state_root)
    with SqliteTaskStore() as store:
        daemon = LocalOeosDaemon(service(store, lease), state_path=state_root / "daemon-state.json")
        handle = daemon.start()
        raw = handle.state_path.read_bytes()
        moved = root / "retained_ic"
        link = root / "intelligence_community"
        assert moved.parent == link.parent == root
        link.rename(moved)
        outside = tmp_path / "outside"
        outside_state = outside / "odni/oeos_control/daemon-state.json"
        outside_state.parent.mkdir(parents=True)
        outside_state.write_bytes(raw)
        protect_owner_only(outside_state)
        if os.name == "nt":
            subprocess.run(
                ["cmd", "/c", "mklink", "/J", str(link), str(outside)],
                check=True,
                capture_output=True,
                text=True,
            )
            assert link.is_junction()
        else:
            link.symlink_to(outside, target_is_directory=True)
            assert link.is_symlink()
        try:
            with pytest.raises(SecurityPortError) as refused:
                handle.stop(timeout_seconds=5)
            assert refused.value.code == "DAEMON_STATE_OWNERSHIP_LOST"
            assert outside_state.read_bytes() == raw
            assert tuple(
                p.relative_to(outside).as_posix() for p in outside.rglob("*") if p.is_file()
            ) == ("odni/oeos_control/daemon-state.json",)
        finally:
            if os.name == "nt":
                link.rmdir()
            else:
                link.unlink()
            moved.rename(link)
            handle.stop(timeout_seconds=5)
        assert not handle.state_path.exists()
