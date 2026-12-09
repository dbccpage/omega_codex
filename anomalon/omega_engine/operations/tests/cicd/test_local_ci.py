"""Host-bound and adversarial tests for the strict local-CI adapter."""

from __future__ import annotations

import hashlib
import inspect
import os
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace
from typing import NamedTuple

import pytest

from anomalon.omega_engine.operations.domain import cicd as protocol
from anomalon.omega_engine.operations.infrastructure.cicd import (
    local_ci_execution as execution,
)
from anomalon.omega_engine.operations.infrastructure.cicd import local_ci_host as host
from anomalon.omega_engine.operations.infrastructure.cicd import (
    local_ci_repository as repository_adapter,
)
from anomalon.omega_engine.operations.infrastructure.cicd import (
    local_ci_runtime as runtime,
)
from anomalon.omega_engine.operations.infrastructure.cicd.serialization import (
    canonical_local_ci_json_bytes,
    parse_local_ci_receipt_bytes,
)
from anomalon.omega_engine.operations.infrastructure.cicd.storage import (
    load_local_ci_receipt,
    write_local_ci_receipt_atomic,
)
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
    build_gate_result,
    build_local_ci_receipt,
)

NONCE = "3" * 64


@pytest.mark.parametrize("failed_batch", [None, 1])
def test_large_rust_manifest_batches_preserve_inputs_and_failure(
    tmp_path, monkeypatch, failed_batch
):
    manifest = protocol.CanonicalCandidateManifestV1(
        base_oid="1" * 40,
        head_oid="2" * 40,
        entries=tuple(
            protocol.CandidateManifestEntryV1(
                path=f"src/{i:04d}_{'x' * 80}.rs",
                blob_oid="3" * 40,
                content_sha256="4" * 64,
            )
            for i in range(600)
        ),
    )
    calls = []

    def run(argv, **kwargs):
        calls.append((argv, kwargs["timeout"]))
        assert len(subprocess.list2cmdline(argv).encode("utf-16-le")) // 2 <= 24000
        return SimpleNamespace(
            returncode=1 if len(calls) - 1 == failed_batch else 0, stdout=b"", stderr=b""
        )

    monkeypatch.setattr(execution, "_run_bounded_process", run)
    result = execution._run_active_gate(
        SimpleNamespace(root=tmp_path),
        gate=protocol.active_gate_specs()[0],
        manifest=manifest,
        aggregate_deadline=execution.time.monotonic() + 90,
        rustfmt_executable="rustfmt",
    )
    expected = [entry.path for entry in manifest.entries]
    visited = [path for argv, _ in calls for path in argv[4:]]
    assert len(calls) >= 2
    assert result.resolved_inputs == tuple(expected)
    assert calls[-1][1] <= calls[0][1]
    if failed_batch is None:
        assert visited == expected
        assert result.status is protocol.GateStatus.PASS
    else:
        assert len(calls) == failed_batch + 1
        assert visited == expected[:len(visited)]
        assert result.status is protocol.GateStatus.FAIL


def test_rustfmt_rejects_single_oversized_input():
    with pytest.raises(protocol.LocalCiReceiptError, match="command bound"):
        execution._rustfmt_batches(["rustfmt", "--check", "x" * 24000], 1)


class GitFixture(NamedTuple):
    root: Path
    base: str
    head: str


def _git(root: Path, *arguments: str) -> str:
    completed = subprocess.run(
        ["git", "-C", str(root), *arguments],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    return completed.stdout.strip()


def _write(root: Path, relative: str, value: str) -> None:
    target = root.joinpath(*relative.split("/"))
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(value, encoding="utf-8", newline="\n")


def _write_fake_executable(path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if os.name == "nt":
        path.write_bytes(b"MZ\x00\x00fixture")
    else:
        path.write_bytes(b"#!/bin/sh\nexit 0\n")
        path.chmod(0o755)


@pytest.fixture
def git_repository(tmp_path: Path) -> GitFixture:
    root = tmp_path / "repository"
    root.mkdir()
    _git(root, "init", "--quiet")
    _git(root, "config", "user.email", "local-ci@example.invalid")
    _git(root, "config", "user.name", "Local CI Fixture")
    for _, path in repository_adapter._anchor_path_pairs():
        _write(root, path, f"# exact evaluator fixture: {path}\n")
    _write(root, "README.md", "base\n")
    _write(root, "delete.txt", "delete me\n")
    _write(root, "literal[1].txt", "base literal\n")
    _write(root, "old.txt", "rename me\n")
    _git(root, "add", "--all")
    _git(root, "commit", "--quiet", "-m", "base")
    base = _git(root, "rev-parse", "HEAD")
    _git(root, "update-ref", "refs/remotes/origin/main", base)

    _write(root, "README.md", "head\n")
    _write(root, "literal[1].txt", "head literal\n")
    (root / "delete.txt").unlink()
    (root / "old.txt").rename(root / "renamed.txt")
    _write(root, "src/lib.rs", "pub fn exact() {}\n")
    _git(root, "add", "--all")
    _git(root, "commit", "--quiet", "-m", "candidate")
    head = _git(root, "rev-parse", "HEAD")
    return GitFixture(root=root, base=base, head=head)


def _invocation(state: GitFixture) -> protocol.LocalCiInvocationV1:
    repository = repository_adapter._open_repository(state.root)
    return host._construct_invocation(
        repository,
        expected_head=state.head,
        expected_main=state.base,
        nonce=NONCE,
    )


def _passing_receipt(
    invocation: protocol.LocalCiInvocationV1,
) -> protocol.LocalCiExecutionReceiptV3:
    results = tuple(
        build_gate_result(
            gate,
            invocation.candidate_manifest,
            status=protocol.GateStatus.PASS,
            exit_code=0,
            duration_ms=1,
            detail="measured fixture pass",
        )
        for gate in protocol.active_gate_specs()
    )
    return build_local_ci_receipt(
        invocation,
        observed_head_after=invocation.expected_head,
        observed_main_after=invocation.expected_main,
        results=results,
    )


def _main_arguments(state: GitFixture, target: Path) -> list[str]:
    return [
        "--repository",
        str(state.root),
        "--trusted-head",
        state.head,
        "--expected-head",
        state.head,
        "--expected-main",
        state.base,
        "--nonce",
        NONCE,
        "--report-file",
        str(target),
    ]


def _trusted_clone(state: GitFixture, target: Path) -> Path:
    subprocess.run(
        [
            "git",
            "-c",
            "core.autocrlf=false",
            "clone",
            "--quiet",
            "--no-local",
            str(state.root),
            str(target),
        ],
        check=True,
        capture_output=True,
    )
    _git(target, "config", "core.autocrlf", "false")
    _git(target, "update-ref", "refs/remotes/origin/main", state.base)
    return target


def _commit_anchor_mutation(state: GitFixture, path: str) -> GitFixture:
    _write(state.root, path, "# candidate-mutated evaluator\n")
    _git(state.root, "add", "--", path)
    _git(state.root, "commit", "--quiet", "-m", f"mutate {path}")
    return GitFixture(state.root, state.base, _git(state.root, "rev-parse", "HEAD"))


def test_candidate_manifest_is_no_rename_sorted_and_preserves_tombstones(
    git_repository: GitFixture,
) -> None:
    state = git_repository
    manifest = host.build_candidate_manifest(
        state.root,
        expected_main=state.base,
        expected_head=state.head,
    )
    paths = tuple(entry.path for entry in manifest.entries)
    assert paths == tuple(sorted(paths, key=lambda value: value.encode("utf-8")))
    entries = {entry.path: entry for entry in manifest.entries}
    assert entries["old.txt"].blob_oid is None
    assert entries["delete.txt"].content_sha256 is None
    assert entries["renamed.txt"].blob_oid is not None
    assert entries["src/lib.rs"].content_sha256 is not None
    assert entries["literal[1].txt"].blob_oid is not None


def test_blob_reader_resolves_literal_tree_entry_then_reads_oid(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    calls: list[tuple[str, ...]] = []
    original = repository_adapter._GitRepository.run

    def recording(self: object, *arguments: str, **keywords: object) -> bytes:
        calls.append(arguments)
        return original(self, *arguments, **keywords)

    monkeypatch.setattr(repository_adapter._GitRepository, "run", recording)
    oid = host.resolve_blob_oid(state.root, state.head, "README.md")
    assert host.read_blob_by_oid(state.root, oid) == b"head\n"
    assert any(call[:2] == ("ls-tree", "-z") for call in calls)
    assert any(call[:2] == ("cat-file", "blob") for call in calls)
    assert not any(
        ":" in item and not item.startswith(":(literal)")
        for call in calls
        for item in call
    )


def test_git_override_environment_is_refused(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("GIT_ALTERNATE_OBJECT_DIRECTORIES", "elsewhere")
    with pytest.raises(protocol.LocalCiReceiptError, match="override variables"):
        host.build_candidate_manifest(
            git_repository.root,
            expected_main=git_repository.base,
            expected_head=git_repository.head,
        )


@pytest.mark.parametrize(
    "suffix",
    (".exe", ".cmd") if os.name == "nt" else ("",),
)
def test_repo_local_git_executable_or_command_shim_refuses_without_spawn(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
    suffix: str,
) -> None:
    state = git_repository
    candidate = state.root / f"git{suffix}"
    _write_fake_executable(candidate)
    monkeypatch.setenv("PATH", str(state.root))
    if os.name == "nt":
        monkeypatch.setenv("PATHEXT", ".EXE;.CMD;.BAT")

    def forbidden(*args: object, **kwargs: object) -> object:
        raise AssertionError("untrusted Git path must refuse before spawn")

    monkeypatch.setattr(subprocess, "run", forbidden)
    with pytest.raises(protocol.LocalCiReceiptError, match="outside"):
        repository_adapter._GitRepository(state.root)


def test_reparse_git_resolution_refuses_without_spawn(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    git = shutil.which("git")
    assert git is not None
    git_path = Path(os.path.abspath(git))
    original_reparse = runtime._path_has_reparse_attribute
    monkeypatch.setattr(runtime.shutil, "which", lambda name: str(git_path))
    monkeypatch.setattr(
        runtime,
        "_path_has_reparse_attribute",
        lambda path: True
        if runtime._same_path(path, git_path)
        else original_reparse(path),
    )

    def forbidden(*args: object, **kwargs: object) -> object:
        raise AssertionError("reparse Git path must refuse before spawn")

    monkeypatch.setattr(subprocess, "run", forbidden)
    with pytest.raises(protocol.LocalCiReceiptError) as caught:
        repository_adapter._GitRepository(state.root)
    assert caught.value.code is protocol.LocalCiReceiptErrorCode.REPARSE_POINT_REFUSED


def test_replace_refs_are_refused(git_repository: GitFixture) -> None:
    state = git_repository
    _git(state.root, "replace", state.base, state.head)
    with pytest.raises(protocol.LocalCiReceiptError, match="refs/replace"):
        host.build_candidate_manifest(
            state.root,
            expected_main=state.base,
            expected_head=state.head,
        )


def test_alternate_object_file_is_refused(git_repository: GitFixture) -> None:
    state = git_repository
    alternates = state.root / ".git" / "objects" / "info" / "alternates"
    alternate_objects = state.root.parent / "alternate-objects"
    alternate_objects.mkdir()
    alternates.write_text(str(alternate_objects) + "\n", encoding="utf-8")
    with pytest.raises(protocol.LocalCiReceiptError, match="alternates"):
        host.build_candidate_manifest(
            state.root,
            expected_main=state.base,
            expected_head=state.head,
        )


def test_shallow_repository_observation_is_refused(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    repository = repository_adapter._GitRepository(git_repository.root)
    original = repository.run

    def shallow(*arguments: str, **keywords: object) -> bytes:
        if arguments == ("rev-parse", "--is-shallow-repository"):
            return b"true\n"
        return original(*arguments, **keywords)

    monkeypatch.setattr(repository, "run", shallow)
    with pytest.raises(protocol.LocalCiReceiptError, match="shallow"):
        repository.assert_repository_floor()


def test_multiple_merge_bases_are_refused(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    repository = repository_adapter._open_repository(state.root)
    original = repository.run

    def ambiguous(*arguments: str, **keywords: object) -> bytes:
        if arguments[:2] == ("merge-base", "--all"):
            return f"{state.base}\n{'f' * 40}\n".encode()
        return original(*arguments, **keywords)

    monkeypatch.setattr(repository, "run", ambiguous)
    with pytest.raises(protocol.LocalCiReceiptError, match="sole exact merge base"):
        repository.assert_base_relation(
            expected_main=state.base,
            expected_head=state.head,
        )


def test_wrong_canonical_root_is_refused(git_repository: GitFixture) -> None:
    subdirectory = git_repository.root / "src"
    with pytest.raises(protocol.LocalCiReceiptError, match="top level"):
        host.build_candidate_manifest(
            subdirectory,
            expected_main=git_repository.base,
            expected_head=git_repository.head,
        )


def test_dirty_worktree_refuses_invocation(git_repository: GitFixture) -> None:
    state = git_repository
    _write(state.root, "untracked.txt", "dirty\n")
    repository = repository_adapter._open_repository(state.root)
    with pytest.raises(protocol.LocalCiReceiptError, match="not exactly clean"):
        host._construct_invocation(
            repository,
            expected_head=state.head,
            expected_main=state.base,
            nonce=NONCE,
        )


def test_main_does_not_fetch_or_fallback_when_origin_main_is_missing(
    git_repository: GitFixture,
) -> None:
    state = git_repository
    _git(state.root, "update-ref", "-d", "refs/remotes/origin/main")
    _git(state.root, "branch", "main", state.base)
    repository = repository_adapter._open_repository(state.root)
    with pytest.raises(protocol.LocalCiReceiptError, match="Git observation failed"):
        host._construct_invocation(
            repository,
            expected_head=state.head,
            expected_main=state.base,
            nonce=NONCE,
        )


def test_main_requires_expected_main_ancestor_and_exact_merge_base(
    git_repository: GitFixture,
) -> None:
    state = git_repository
    unrelated = state.root.parent / "unrelated"
    unrelated.mkdir()
    _git(unrelated, "init", "--quiet")
    _git(unrelated, "config", "user.email", "local-ci@example.invalid")
    _git(unrelated, "config", "user.name", "Local CI Fixture")
    _write(unrelated, "x", "x\n")
    _git(unrelated, "add", "x")
    _git(unrelated, "commit", "--quiet", "-m", "unrelated")
    oid = _git(unrelated, "rev-parse", "HEAD")
    _git(state.root, "fetch", "--quiet", str(unrelated), oid)
    with pytest.raises(protocol.LocalCiReceiptError):
        host.build_candidate_manifest(
            state.root,
            expected_main=oid,
            expected_head=state.head,
        )


def test_anchor_worktree_blob_mismatch_refuses(git_repository: GitFixture) -> None:
    state = git_repository
    invocation = _invocation(state)
    anchor = invocation.evaluator_anchors[0]
    _write(state.root, anchor.path, "substituted\n")
    with pytest.raises(protocol.LocalCiReceiptError, match="not exactly clean"):
        host.execute_local_ci_invocation(state.root, invocation=invocation)


def test_reparse_evaluator_path_refuses_before_gate_dispatch(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    invocation = _invocation(state)
    target = state.root.joinpath(*invocation.evaluator_anchors[0].path.split("/"))
    original = runtime._path_has_reparse_attribute
    monkeypatch.setattr(
        runtime,
        "_path_has_reparse_attribute",
        lambda path: True if runtime._same_path(path, target) else original(path),
    )
    with pytest.raises(protocol.LocalCiReceiptError) as caught:
        host.execute_local_ci_invocation(state.root, invocation=invocation)
    assert caught.value.code is protocol.LocalCiReceiptErrorCode.REPARSE_POINT_REFUSED


def test_main_refuses_expected_head_mismatch_before_gates(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    called = False

    def forbidden(*args: object, **kwargs: object) -> object:
        nonlocal called
        called = True
        raise AssertionError("gate executor must not run")

    monkeypatch.setattr(host, "execute_trusted_local_ci_invocation", forbidden)
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"
    arguments = _main_arguments(state, target)
    arguments[arguments.index("--expected-head") + 1] = "f" * 40
    assert host.main(arguments) == 2
    assert not called
    assert not target.exists()


def test_main_refuses_expected_main_mismatch_before_gates(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"
    arguments = _main_arguments(state, target)
    arguments[arguments.index("--expected-main") + 1] = "f" * 40
    assert host.main(arguments) == 2
    assert not target.exists()


def test_main_emits_exactly_one_results_sha256_line_after_atomic_write(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    state = git_repository
    invocation = _invocation(state)
    receipt = _passing_receipt(invocation)
    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    monkeypatch.setattr(
        host, "execute_trusted_local_ci_invocation", lambda *a, **k: receipt
    )
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"
    assert (
        host.main(
            _main_arguments(state, target),
            receipt_writer=write_local_ci_receipt_atomic,
        )
        == 0
    )
    captured = capsys.readouterr()
    assert captured.err == ""
    assert captured.out == f"OMEGA_LOCAL_CI_RESULTS_SHA256={receipt.results_sha256}\n"
    assert list(report_dir.iterdir()) == [target]
    assert load_local_ci_receipt(target) == receipt


def test_main_writes_only_requested_external_report_file(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    invocation = _invocation(state)
    receipt = _passing_receipt(invocation)
    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    monkeypatch.setattr(
        host, "execute_trusted_local_ci_invocation", lambda *a, **k: receipt
    )
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"

    assert (
        host.main(
            _main_arguments(state, target),
            receipt_writer=write_local_ci_receipt_atomic,
        )
        == 0
    )
    assert tuple(report_dir.iterdir()) == (target,)
    assert load_local_ci_receipt(target) == receipt
    assert _git(state.root, "status", "--porcelain=v1") == ""


def test_main_returns_nonzero_on_required_skip(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    monkeypatch.setattr(host, "repo_root", lambda: state.root)

    def refusal(*args: object, **kwargs: object) -> object:
        raise protocol.LocalCiReceiptError(
            protocol.LocalCiReceiptErrorCode.REQUIRED_GATE_NONPASS,
            "required gate did not pass",
        )

    monkeypatch.setattr(host, "execute_trusted_local_ci_invocation", refusal)
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"
    assert host.main(_main_arguments(state, target)) == 2
    assert not target.exists()


def test_main_does_not_emit_results_sha256_when_atomic_write_fails(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    state = git_repository
    receipt = _passing_receipt(_invocation(state))
    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    monkeypatch.setattr(
        host, "execute_trusted_local_ci_invocation", lambda *a, **k: receipt
    )

    def failed_write(*args: object, **kwargs: object) -> None:
        raise protocol.LocalCiReceiptError(
            protocol.LocalCiReceiptErrorCode.IO_ERROR,
            "measured write failure",
        )

    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"
    assert host.main(_main_arguments(state, target), receipt_writer=failed_write) == 2
    captured = capsys.readouterr()
    assert "OMEGA_LOCAL_CI_RESULTS_SHA256=" not in captured.out


def test_main_returns_nonzero_on_atomic_write_failure(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    receipt = _passing_receipt(_invocation(state))
    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    monkeypatch.setattr(
        host, "execute_trusted_local_ci_invocation", lambda *a, **k: receipt
    )

    def failed_write(*_args: object, **_kwargs: object) -> None:
        raise protocol.LocalCiReceiptError(
            protocol.LocalCiReceiptErrorCode.IO_ERROR,
            "measured write failure",
        )

    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"
    assert host.main(_main_arguments(state, target), receipt_writer=failed_write) == 2


def test_main_returns_nonzero_on_receipt_build_failure(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    monkeypatch.setattr(host, "repo_root", lambda: state.root)

    def failed_build(*_args: object, **_kwargs: object) -> object:
        raise protocol.LocalCiReceiptError(
            protocol.LocalCiReceiptErrorCode.INVALID_RECORD,
            "receipt construction failed",
        )

    monkeypatch.setattr(host, "execute_trusted_local_ci_invocation", failed_build)
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"
    assert host.main(_main_arguments(state, target)) == 2
    assert not target.exists()


def test_main_requires_expected_main_and_head_to_resolve_as_commits(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    spawned = False

    def forbidden(*_args: object, **_kwargs: object) -> object:
        nonlocal spawned
        spawned = True
        raise AssertionError("non-commit input reached gate execution")

    monkeypatch.setattr(host, "execute_trusted_local_ci_invocation", forbidden)
    blob_oid = _git(state.root, "hash-object", "-w", "README.md")
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    for field in ("--expected-head", "--expected-main"):
        target = report_dir / f"local-ci-{NONCE}.json"
        arguments = _main_arguments(state, target)
        arguments[arguments.index(field) + 1] = blob_oid
        assert host.main(arguments) == 2
        assert not target.exists()
    assert spawned is False


@pytest.mark.parametrize("option", ["--fix", "--test", "--no-contracts"])
def test_main_refuses_fix_test_and_no_contracts_options(option: str) -> None:
    with pytest.raises(SystemExit) as caught:
        host.main([option])
    assert caught.value.code == 2


def test_main_requires_absolute_nonce_scoped_absent_external_report(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    wrong_name = report_dir / "report.json"
    assert host.main(_main_arguments(state, wrong_name)) == 2
    relative = Path(f"local-ci-{NONCE}.json")
    assert host.main(_main_arguments(state, relative)) == 2
    inside = state.root / f"local-ci-{NONCE}.json"
    assert host.main(_main_arguments(state, inside)) == 2


def test_main_refuses_origin_main_drift(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    invocation = _invocation(state)

    def drift(*args: object, **kwargs: object) -> tuple[protocol.GateResult, ...]:
        _git(state.root, "update-ref", "refs/remotes/origin/main", state.head)
        return tuple(
            build_gate_result(
                gate,
                invocation.candidate_manifest,
                status=protocol.GateStatus.PASS,
                exit_code=0,
                duration_ms=1,
                detail="measured pass",
            )
            for gate in protocol.active_gate_specs()
        )

    monkeypatch.setattr(host, "_execute_gate_catalog", drift)
    with pytest.raises(protocol.LocalCiReceiptError, match="origin/main"):
        host.execute_local_ci_invocation(state.root, invocation=invocation)


def test_main_observes_fixed_origin_main_before_and_after_gates(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    invocation = _invocation(state)
    results = tuple(
        build_gate_result(
            gate,
            invocation.candidate_manifest,
            status=protocol.GateStatus.PASS,
            exit_code=0,
            duration_ms=1,
            detail="measured pass",
        )
        for gate in protocol.active_gate_specs()
    )
    order: list[str] = []
    monkeypatch.setattr(
        host,
        "_construct_invocation",
        lambda *args, **kwargs: order.append("bindings") or invocation,
    )
    monkeypatch.setattr(
        host,
        "_execute_gate_catalog",
        lambda *args, **kwargs: order.append("gates") or results,
    )
    monkeypatch.setattr(
        host,
        "_observe_repository",
        lambda *args, **kwargs: order.append("after") or (state.head, state.base),
    )
    original_build = build_local_ci_receipt

    def build(*args: object, **kwargs: object) -> protocol.LocalCiExecutionReceiptV3:
        order.append("receipt")
        return original_build(*args, **kwargs)

    monkeypatch.setattr(host, "build_local_ci_receipt", build)
    host.execute_local_ci_invocation(state.root, invocation=invocation)
    assert order == ["bindings", "gates", "after", "receipt"]


def test_zero_rust_inputs_pass_without_process_spawn(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    manifest = host.build_candidate_manifest(
        state.root,
        expected_main=state.base,
        expected_head=state.head,
    )
    no_rust = protocol.CanonicalCandidateManifestV1(
        base_oid=manifest.base_oid,
        head_oid=manifest.head_oid,
        entries=tuple(
            entry for entry in manifest.entries if not entry.path.endswith(".rs")
        ),
    )

    def forbidden(*args: object, **kwargs: object) -> object:
        raise AssertionError("zero-input rustfmt must not spawn")

    monkeypatch.setattr(subprocess, "run", forbidden)
    gate = protocol.active_gate_specs()[0]
    result = execution._run_active_gate(
        SimpleNamespace(root=state.root),
        gate=gate,
        manifest=no_rust,
        aggregate_deadline=execution.time.monotonic() + 10,
    )
    assert result.status is protocol.GateStatus.PASS
    assert result.resolved_inputs == ()


def test_repo_local_rustfmt_shim_refuses_without_spawn(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    manifest = host.build_candidate_manifest(
        state.root,
        expected_main=state.base,
        expected_head=state.head,
    )
    suffix = ".cmd" if os.name == "nt" else ""
    candidate = state.root / f"rustfmt{suffix}"
    _write_fake_executable(candidate)
    monkeypatch.setattr(runtime.shutil, "which", lambda name: str(candidate))

    def forbidden(*args: object, **kwargs: object) -> object:
        raise AssertionError("repo-local rustfmt must refuse before spawn")

    monkeypatch.setattr(subprocess, "run", forbidden)
    with pytest.raises(protocol.LocalCiReceiptError, match="outside"):
        execution._run_active_gate(
            SimpleNamespace(root=state.root),
            gate=protocol.active_gate_specs()[0],
            manifest=manifest,
            aggregate_deadline=execution.time.monotonic() + 10,
        )


def test_reparse_rustfmt_resolution_refuses_without_spawn(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    manifest = host.build_candidate_manifest(
        state.root,
        expected_main=state.base,
        expected_head=state.head,
    )
    suffix = ".exe" if os.name == "nt" else ""
    candidate = tmp_path / "trusted-tools" / f"rustfmt{suffix}"
    _write_fake_executable(candidate)
    original_reparse = runtime._path_has_reparse_attribute
    monkeypatch.setattr(runtime.shutil, "which", lambda name: str(candidate))
    monkeypatch.setattr(
        runtime,
        "_path_has_reparse_attribute",
        lambda path: True
        if runtime._same_path(path, candidate)
        else original_reparse(path),
    )

    def forbidden(*args: object, **kwargs: object) -> object:
        raise AssertionError("reparse rustfmt must refuse before spawn")

    monkeypatch.setattr(subprocess, "run", forbidden)
    with pytest.raises(protocol.LocalCiReceiptError) as caught:
        execution._run_active_gate(
            SimpleNamespace(root=state.root),
            gate=protocol.active_gate_specs()[0],
            manifest=manifest,
            aggregate_deadline=execution.time.monotonic() + 10,
        )
    assert caught.value.code is protocol.LocalCiReceiptErrorCode.REPARSE_POINT_REFUSED


def test_repo_local_python_interpreter_refuses_without_spawn(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    manifest = host.build_candidate_manifest(
        state.root,
        expected_main=state.base,
        expected_head=state.head,
    )
    suffix = ".exe" if os.name == "nt" else ""
    candidate = state.root / f"python{suffix}"
    _write_fake_executable(candidate)
    monkeypatch.setattr(execution.sys, "executable", str(candidate))

    def forbidden(*args: object, **kwargs: object) -> object:
        raise AssertionError("repo-local interpreter must refuse before spawn")

    monkeypatch.setattr(subprocess, "run", forbidden)
    with pytest.raises(protocol.LocalCiReceiptError, match="outside"):
        execution._run_active_gate(
            SimpleNamespace(root=state.root),
            gate=protocol.active_gate_specs()[1],
            manifest=manifest,
            aggregate_deadline=execution.time.monotonic() + 10,
        )


def test_child_process_environment_does_not_retain_path() -> None:
    environment = execution._execution_environment()
    assert "PATH" not in {key.upper() for key in environment}


def test_quarantined_gate_never_spawns(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    manifest = host.build_candidate_manifest(
        state.root,
        expected_main=state.base,
        expected_head=state.head,
    )
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda *args, **kwargs: (_ for _ in ()).throw(AssertionError("spawned")),
    )
    with pytest.raises(protocol.LocalCiReceiptError) as caught:
        execution._run_active_gate(
            SimpleNamespace(root=state.root),
            gate=protocol.quarantined_gate_specs()[0],
            manifest=manifest,
            aggregate_deadline=execution.time.monotonic() + 10,
        )
    assert caught.value.code is protocol.LocalCiReceiptErrorCode.QUARANTINED_ROUTE


def test_gate_timeout_sum_and_aggregate_timeout_are_nested() -> None:
    assert sum(gate.timeout_seconds for gate in protocol.active_gate_specs()) == 3570
    assert 3570 < execution._AGGREGATE_TIMEOUT_SECONDS == 3600


def test_expired_aggregate_deadline_does_not_spawn(
    git_repository: GitFixture,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    manifest = host.build_candidate_manifest(
        state.root,
        expected_main=state.base,
        expected_head=state.head,
    )
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda *args, **kwargs: (_ for _ in ()).throw(AssertionError("spawned")),
    )
    result = execution._run_active_gate(
        SimpleNamespace(root=state.root),
        gate=protocol.active_gate_specs()[0],
        manifest=manifest,
        aggregate_deadline=execution.time.monotonic() - 1,
    )
    assert result.status is protocol.GateStatus.TIMEOUT


def test_production_python_gates_use_sys_executable_minus_b_and_no_private_route_map() -> (
    None
):
    source = (
        inspect.getsource(execution._run_active_gate)
        + inspect.getsource(execution._python_gate_batches)
        + inspect.getsource(execution._isolate_python_batch)
    )
    assert 'resolved_argv[:2] != (sys.executable, "-B")' in source
    assert "_isolate_python_batch" in inspect.getsource(execution._run_active_gate)
    assert '"-I"' in inspect.getsource(execution._isolate_python_batch)
    assert '["py"' not in source and "'py'" not in source


def test_git_boundary_never_uses_revision_path_shorthand_or_fetch() -> None:
    source = inspect.getsource(host) + inspect.getsource(repository_adapter)
    assert 'cat-file", "blob"' in source
    assert 'f"{revision}:{path}"' not in source
    assert '"fetch"' not in inspect.getsource(repository_adapter._GitRepository)
    assert '"--no-renames"' in source
    assert '"--no-ext-diff"' in source
    assert '"--no-textconv"' in source


def test_fabricated_structurally_valid_pass_without_trusted_gate_spawn_refuses(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    trusted = _trusted_clone(state, tmp_path / "trusted")
    baseline = host.derive_trusted_evaluator_baseline(trusted, trusted_head=state.head)
    candidate_authored_pass = _passing_receipt(_invocation(state))
    fake_path = "candidate_evidence/local_ci_pass.json"
    fake = state.root.joinpath(*fake_path.split("/"))
    fake.parent.mkdir(parents=True)
    fake.write_bytes(canonical_local_ci_json_bytes(candidate_authored_pass))
    _git(state.root, "add", "--", fake_path)
    _git(state.root, "commit", "--quiet", "-m", "candidate-authored PASS evidence")
    candidate = GitFixture(
        state.root, state.base, _git(state.root, "rev-parse", "HEAD")
    )
    assert _git(candidate.root, "status", "--porcelain=v1") == ""
    assert (
        parse_local_ci_receipt_bytes(fake.read_bytes()).verdict
        is protocol.LocalCiVerdict.PREFLIGHT_PASS
    )

    spawned = False

    def no_trusted_spawn(*_args: object, **_kwargs: object) -> object:
        nonlocal spawned
        spawned = True
        raise protocol.LocalCiReceiptError(
            protocol.LocalCiReceiptErrorCode.INVALID_RECORD,
            "trusted gate execution unavailable",
        )

    monkeypatch.setattr(host, "_execute_gate_catalog", no_trusted_spawn)
    with pytest.raises(protocol.LocalCiReceiptError, match="trusted gate execution"):
        host.execute_trusted_local_ci_invocation(
            candidate.root,
            invocation=_invocation(candidate),
            trusted_repository=trusted,
            trusted_head=state.head,
            trusted_baseline=baseline,
        )
    assert spawned is True


def test_results_sha256_is_constructed_by_trusted_executor_not_candidate() -> None:
    parameters = inspect.signature(host.execute_trusted_local_ci_invocation).parameters
    assert "results" not in parameters
    source = inspect.getsource(host.execute_trusted_local_ci_invocation)
    assert "results = _execute_gate_catalog(" in source
    assert "build_local_ci_receipt(" in source


def _assert_candidate_anchor_mutation_refuses(
    state: GitFixture,
    *,
    trusted: Path,
    path: str,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    baseline = host.derive_trusted_evaluator_baseline(trusted, trusted_head=state.head)
    mutated = _commit_anchor_mutation(state, path)
    spawned = False

    def forbidden(*_args: object, **_kwargs: object) -> object:
        nonlocal spawned
        spawned = True
        raise AssertionError("anchor mismatch must refuse before gate spawn")

    monkeypatch.setattr(host, "_execute_gate_catalog", forbidden)
    with pytest.raises(protocol.LocalCiReceiptError, match="trusted-HEAD baseline"):
        host.execute_trusted_local_ci_invocation(
            mutated.root,
            invocation=_invocation(mutated),
            trusted_repository=trusted,
            trusted_head=state.head,
            trusted_baseline=baseline,
        )
    assert spawned is False


def test_candidate_local_ci_anchor_mutation_refuses(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    trusted = _trusted_clone(git_repository, tmp_path / "trusted")
    _assert_candidate_anchor_mutation_refuses(
        git_repository,
        trusted=trusted,
        path="anomalon/omega_engine/operations/infrastructure/cicd/local_ci_host.py",
        monkeypatch=monkeypatch,
    )


def test_candidate_protocol_anchor_mutation_refuses(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    trusted = _trusted_clone(git_repository, tmp_path / "trusted")
    _assert_candidate_anchor_mutation_refuses(
        git_repository,
        trusted=trusted,
        path="anomalon/omega_engine/operations/entrypoints/local_ci_receipt_verifier.py",
        monkeypatch=monkeypatch,
    )


def test_candidate_active_gate_anchor_mutation_refuses(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    trusted = _trusted_clone(git_repository, tmp_path / "trusted")
    active_gate_path = next(
        path
        for name, path in repository_adapter._anchor_path_pairs()
        if not name.startswith("local_ci_")
    )
    _assert_candidate_anchor_mutation_refuses(
        git_repository,
        trusted=trusted,
        path=active_gate_path,
        monkeypatch=monkeypatch,
    )


def test_changed_candidate_host_protocol_or_gate_anchor_refuses_before_any_gate_spawn(
    git_repository: GitFixture,
) -> None:
    state = git_repository
    baseline = host.derive_trusted_evaluator_baseline(
        state.root, trusted_head=state.head
    )
    for _, path in repository_adapter._anchor_path_pairs():
        target = state.root.joinpath(*path.split("/"))
        original = target.read_bytes()
        target.write_bytes(original + b"# changed\n")
        with pytest.raises(protocol.LocalCiReceiptError):
            host.validate_candidate_evaluator_anchors(
                state.root,
                candidate_head=state.head,
                trusted_baseline=baseline,
            )
        target.write_bytes(original)


def test_trusted_baseline_binds_exact_names_paths_blob_oids_and_content_sha256(
    git_repository: GitFixture,
) -> None:
    state = git_repository
    baseline = host.derive_trusted_evaluator_baseline(
        state.root, trusted_head=state.head
    )
    assert len(baseline) == 23
    assert tuple((anchor.name, anchor.path) for anchor in baseline) == (
        (
            "cargo_impacted_crate_tests_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/cargo_impacted_crate_tests.py",
        ),
        (
            "challenge_canonical_json_claim_ratchet_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/challenge_harness_lints.py",
        ),
        (
            "challenge_import_boundary_ratchet_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/challenge_harness_lints.py",
        ),
        (
            "challenge_prompt_leak_ratchet_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/challenge_harness_lints.py",
        ),
        (
            "challenge_provider_path_ratchet_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/challenge_harness_lints.py",
        ),
        (
            "challenge_run_roots_ratchet_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/challenge_harness_lints.py",
        ),
        (
            "contracts_import_boundary_v1",
            "omega_engine_governance/frontend/cli/import_boundary_cli.py",
        ),
        (
            "dda_tape_native_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/ddc_tape_native.py",
        ),
        (
            "functional_ownership_v1",
            "tools/check_functional_ownership.py",
        ),
        (
            "gate_truth_schema_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/research_papers_relocated.py",
        ),
        (
            "lean_target_resolution_falsifiers_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/research_papers_relocated.py",
        ),
        (
            "local_ci_execution",
            "anomalon/omega_engine/operations/infrastructure/cicd/local_ci_execution.py",
        ),
        (
            "local_ci_host",
            "anomalon/omega_engine/operations/infrastructure/cicd/local_ci_host.py",
        ),
        ("local_ci_receipt_verifier", "anomalon/omega_engine/operations/entrypoints/local_ci_receipt_verifier.py"),
        (
            "local_ci_repository",
            "anomalon/omega_engine/operations/infrastructure/cicd/local_ci_repository.py",
        ),
        (
            "local_ci_runtime",
            "anomalon/omega_engine/operations/infrastructure/cicd/local_ci_runtime.py",
        ),
        (
            "module_shadow_scan_v1",
            "anomalon/omega_engine/operations/infrastructure/cicd/workflow_validator_registration.py",
        ),
        ("operad_structure_v1", "anomalon/omega_engine/operads/skill_operad/validate_operad.py"),
        (
            "paper_deposit_verify_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/paper_deposit_verify.py",
        ),
        ("rule_gate_v1", "anomalon/omega_engine/operads/skill_operad/skill_compiler/rule_gate.py"),
        (
            "runbook_execution_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/runbook_execution.py",
        ),
        (
            "rust_tautology_ratchet_v1",
            "anomalon/omega_engine/operations/infrastructure/cicd/tautology_allowlist_store.py",
        ),
        (
            "theory_fixture_suite_v1",
            "anomalon/omega_engine/operations/use_cases/cicd/theory_fixture_suite.py",
        ),
    )
    for anchor in baseline:
        assert anchor.blob_oid == host.resolve_blob_oid(
            state.root, state.head, anchor.path
        )
        assert (
            anchor.content_sha256
            == hashlib.sha256(
                host.read_blob_by_oid(state.root, anchor.blob_oid)
            ).hexdigest()
        )


def test_trusted_baseline_reads_replacement_blind_trusted_head_blobs(
    git_repository: GitFixture,
) -> None:
    state = git_repository
    baseline = host.derive_trusted_evaluator_baseline(
        state.root, trusted_head=state.head
    )
    expected = tuple(
        _git(state.root, "rev-parse", f"{state.head}:{path}")
        for _, path in repository_adapter._anchor_path_pairs()
    )
    assert tuple(anchor.blob_oid for anchor in baseline) == expected


def test_dirty_trusted_repository_refuses(git_repository: GitFixture) -> None:
    state = git_repository
    _write(state.root, "dirty-trusted.txt", "uncommitted trusted bytes\n")
    with pytest.raises(protocol.LocalCiReceiptError, match="not exactly clean"):
        host.derive_trusted_evaluator_baseline(
            state.root,
            trusted_head=state.head,
        )


def test_trusted_head_cleanliness_or_baseline_race_after_final_candidate_census_refuses_before_execute_gate_catalog(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    trusted = _trusted_clone(state, tmp_path / "trusted")
    baseline = host.derive_trusted_evaluator_baseline(
        trusted,
        trusted_head=state.head,
    )
    original_validate = host.validate_candidate_evaluator_anchors
    census_count = 0

    def move_trusted_head_after_final_candidate_census(
        *args: object,
        **kwargs: object,
    ) -> tuple[protocol.TrustedEvaluatorAnchorV1, ...]:
        nonlocal census_count
        observed = original_validate(*args, **kwargs)  # type: ignore[arg-type]
        census_count += 1
        if census_count == 2:
            _git(trusted, "config", "user.email", "local-ci@example.invalid")
            _git(trusted, "config", "user.name", "Local CI Fixture")
            _write(trusted, "trusted-race.txt", "clean trusted HEAD move\n")
            _git(trusted, "add", "--", "trusted-race.txt")
            _git(trusted, "commit", "--quiet", "-m", "move trusted HEAD")
            assert _git(trusted, "status", "--porcelain=v1") == ""
        return observed

    spawned = False

    def forbidden(*_args: object, **_kwargs: object) -> object:
        nonlocal spawned
        spawned = True
        raise AssertionError("gate spawned after final trusted baseline race")

    monkeypatch.setattr(
        host,
        "validate_candidate_evaluator_anchors",
        move_trusted_head_after_final_candidate_census,
    )
    monkeypatch.setattr(host, "_execute_gate_catalog", forbidden)
    with pytest.raises(protocol.LocalCiReceiptError, match="trusted repository HEAD"):
        host.execute_trusted_local_ci_invocation(
            state.root,
            invocation=_invocation(state),
            trusted_repository=trusted,
            trusted_head=state.head,
            trusted_baseline=baseline,
        )
    assert census_count == 2
    assert spawned is False


def test_main_refuses_trusted_head_move_before_gate_spawn(
    git_repository: GitFixture,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = git_repository
    spawned = False

    def forbidden(*_args: object, **_kwargs: object) -> object:
        nonlocal spawned
        spawned = True
        raise AssertionError("gate spawned after trusted HEAD mismatch")

    monkeypatch.setattr(host, "repo_root", lambda: state.root)
    monkeypatch.setattr(host, "execute_trusted_local_ci_invocation", forbidden)
    report_dir = tmp_path / "reports"
    report_dir.mkdir()
    target = report_dir / f"local-ci-{NONCE}.json"
    arguments = _main_arguments(state, target)
    arguments[arguments.index("--trusted-head") + 1] = state.base
    assert host.main(arguments) == 2
    assert spawned is False
    assert not target.exists()

def test_batch_manifest_matches_independent_literal_git_observations(git_repository):
    state = git_repository
    repository = repository_adapter._open_repository(state.root)
    manifest = repository_adapter._build_candidate_manifest(
        repository, expected_main=state.base, expected_head=state.head
    )
    for entry in manifest.entries:
        literal = repository_adapter._try_resolve_blob(repository, state.head, entry.path)
        if entry.blob_oid is None:
            assert literal is None
        else:
            assert literal[1] == entry.blob_oid
            _, data = repository_adapter._read_blob(repository, literal[1])
            assert hashlib.sha256(data).hexdigest() == entry.content_sha256


def test_batch_observation_does_not_cache_across_calls(git_repository, monkeypatch):
    state = git_repository
    repository = repository_adapter._open_repository(state.root)
    calls = []
    original = repository.run
    def run(*args, **kwargs):
        calls.append(args)
        return original(*args, **kwargs)
    monkeypatch.setattr(repository, "run", run)
    paths = ["README.md", "literal[1].txt", "renamed.txt", "src/lib.rs"]
    first = repository_adapter._tree_blobs(repository, state.head, paths)
    second = repository_adapter._tree_blobs(repository, state.head, paths)
    assert {p: (b.mode, b.oid, b.size, b.data) for p, b in first.items()} == {
        p: (b.mode, b.oid, b.size, b.data) for p, b in second.items()
    }
    assert len(calls) == 6
    assert sum(args[0] == "ls-tree" for args in calls) == 2


@pytest.mark.parametrize("mutation", [None, "header", "body", "truncate", "trailing", "type"])
def test_batch_blob_substitution_is_refused(mutation):
    data = b"actual source"
    oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    header = f"{oid} blob {len(data)}".encode()
    output = header + b"\n" + data + b"\n"
    if mutation == "header":
        output = b"0" + output[1:]
    elif mutation == "body":
        output = output.replace(data, b"x" + data[1:])
    elif mutation == "truncate":
        output = output[:-2]
    elif mutation == "trailing":
        output += b"extra"
    elif mutation == "type":
        header = header.replace(b"blob", b"tree")
    class Repository:
        def run(self, *args, **kwargs):
            assert kwargs["input_bytes"] == (oid + "\n").encode()
            return header + b"\n" if args[1] == "--batch-check" else output
    if mutation is None:
        assert repository_adapter._read_blobs(Repository(), [oid]) == {oid: data}
    else:
        with pytest.raises(protocol.LocalCiReceiptError):
            repository_adapter._read_blobs(Repository(), [oid])
