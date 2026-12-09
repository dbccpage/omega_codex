"""Independent Git-object replay for strict local-CI v3 receipts."""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import NamedTuple

import pytest

from anomalon.omega_engine.operations.domain import cicd as protocol
from anomalon.omega_engine.operations.infrastructure.cicd import local_ci_host as host
from anomalon.omega_engine.operations.infrastructure.cicd import (
    local_ci_repository as repository_adapter,
)
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
    build_gate_result,
    build_local_ci_receipt,
)
from anomalon.omega_engine.operations.use_cases.cicd.receipt_verifier import (
    verify_local_ci_receipt,
)

NONCE = "9" * 64


class BoundRepository(NamedTuple):
    root: Path
    base: str
    head: str
    invocation: protocol.LocalCiInvocationV1
    receipt: protocol.LocalCiExecutionReceiptV3


def _git(root: Path, *arguments: str) -> str:
    result = subprocess.run(
        ["git", "-C", str(root), *arguments],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    return result.stdout.strip()


def _write(root: Path, relative: str, value: str) -> None:
    target = root.joinpath(*relative.split("/"))
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(value, encoding="utf-8", newline="\n")


@pytest.fixture
def bound_repository(tmp_path: Path) -> BoundRepository:
    root = tmp_path / "bound-repository"
    root.mkdir()
    _git(root, "init", "--quiet")
    _git(root, "config", "user.email", "binding@example.invalid")
    _git(root, "config", "user.name", "Receipt Binding Fixture")
    for _, path in repository_adapter._anchor_path_pairs():
        _write(root, path, f"# evaluator {path}\n")
    _write(root, "carrier.txt", "base\n")
    _git(root, "add", "--all")
    _git(root, "commit", "--quiet", "-m", "base")
    base = _git(root, "rev-parse", "HEAD")
    _git(root, "update-ref", "refs/remotes/origin/main", base)
    _write(root, "carrier.txt", "candidate\n")
    _git(root, "add", "carrier.txt")
    _git(root, "commit", "--quiet", "-m", "candidate")
    head = _git(root, "rev-parse", "HEAD")
    repository = repository_adapter._open_repository(root)
    invocation = host._construct_invocation(
        repository,
        expected_head=head,
        expected_main=base,
        nonce=NONCE,
    )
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
    receipt = build_local_ci_receipt(
        invocation,
        observed_head_after=head,
        observed_main_after=base,
        results=results,
    )
    return BoundRepository(root, base, head, invocation, receipt)


def _observe(state: BoundRepository) -> protocol.LocalCiVerificationInputsV1:
    return host.observe_local_ci_verification_inputs(
        state.root,
        receipt=state.receipt,
        expected_results_sha256=state.receipt.results_sha256,
    )


def test_receipt_replays_exact_git_objects_in_disposable_repository(
    bound_repository: BoundRepository,
) -> None:
    state = bound_repository
    verified = verify_local_ci_receipt(
        state.receipt,
        expected_head=state.head,
        expected_main=state.base,
        nonce=NONCE,
        verification_inputs=_observe(state),
    )
    assert verified == state.receipt


def test_receipt_refuses_source_commit_substitution(
    bound_repository: BoundRepository,
) -> None:
    state = bound_repository
    _git(state.root, "checkout", "--quiet", "--detach", state.base)
    with pytest.raises(protocol.LocalCiReceiptError):
        _observe(state)


def test_receipt_refuses_content_manifest_substitution(
    bound_repository: BoundRepository,
) -> None:
    state = bound_repository
    observed = _observe(state)
    entry = observed.candidate_manifest.entries[0]
    substituted_entry = entry.model_copy(update={"content_sha256": "a" * 64})
    substituted_manifest = protocol.CanonicalCandidateManifestV1(
        base_oid=state.base,
        head_oid=state.head,
        entries=(substituted_entry,),
    )
    substituted = observed.model_copy(
        update={"candidate_manifest": substituted_manifest}
    )
    with pytest.raises(protocol.LocalCiReceiptError) as caught:
        verify_local_ci_receipt(
            state.receipt,
            expected_head=state.head,
            expected_main=state.base,
            nonce=NONCE,
            verification_inputs=substituted,
        )
    assert (
        caught.value.code is protocol.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH
    )


def test_receipt_refuses_evaluator_anchor_substitution(
    bound_repository: BoundRepository,
) -> None:
    state = bound_repository
    observed = _observe(state)
    first = observed.evaluator_anchors[0]
    substituted_anchor = protocol.EvaluatorAnchorV1(
        name=first.name,
        path=first.path,
        blob_oid=first.blob_oid,
        content_sha256="b" * 64,
    )
    substituted = observed.model_copy(
        update={
            "evaluator_anchors": (substituted_anchor, *observed.evaluator_anchors[1:])
        }
    )
    with pytest.raises(protocol.LocalCiReceiptError) as caught:
        verify_local_ci_receipt(
            state.receipt,
            expected_head=state.head,
            expected_main=state.base,
            nonce=NONCE,
            verification_inputs=substituted,
        )
    assert (
        caught.value.code is protocol.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH
    )


def test_receipt_refuses_final_head_change(bound_repository: BoundRepository) -> None:
    state = bound_repository
    _write(state.root, "later.txt", "later\n")
    _git(state.root, "add", "later.txt")
    _git(state.root, "commit", "--quiet", "-m", "later")
    with pytest.raises(protocol.LocalCiReceiptError, match="HEAD"):
        _observe(state)


def test_blob_reader_resolves_exact_tree_entry_before_read(
    bound_repository: BoundRepository,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    state = bound_repository
    calls: list[tuple[str, ...]] = []
    original = repository_adapter._GitRepository.run

    def recording(self: object, *arguments: str, **keywords: object) -> bytes:
        calls.append(arguments)
        return original(self, *arguments, **keywords)

    monkeypatch.setattr(repository_adapter._GitRepository, "run", recording)
    oid = host.resolve_blob_oid(state.root, state.head, "carrier.txt")
    assert host.read_blob_by_oid(state.root, oid) == b"candidate\n"
    tree_index = next(index for index, call in enumerate(calls) if call[0] == "ls-tree")
    blob_index = next(
        index for index, call in enumerate(calls) if call[:2] == ("cat-file", "blob")
    )
    assert tree_index < blob_index
    assert all(f"{state.head}:carrier.txt" not in call for call in calls)
