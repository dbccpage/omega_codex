"""Exact Git-object observation adapter for the local-CI host."""

from __future__ import annotations

import hashlib
import os
import stat
import subprocess
from collections.abc import Sequence
from pathlib import Path, PurePosixPath
from typing import Final

from anomalon.omega_engine.operations.domain.cicd import (
    CandidateManifestEntryV1,
    CanonicalCandidateManifestV1,
    LocalCiReceiptErrorCode,
    PythonGateRouteV1,
    TrustedEvaluatorAnchorV1,
    active_gate_specs,
)
from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
    ensure_gate_catalog,
)
from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_runtime import (
    _LOWER_COMMIT_OID,
    _assert_no_reparse_ancestors,
    _base_process_environment,
    _inside_root,
    _normalize_repo_path,
    _refuse,
    _refuse_git_environment_overrides,
    _require_commit_oid,
    _resolve_trusted_host_executable,
    _same_path,
)

ensure_gate_catalog()

_GIT_COMMAND_TIMEOUT_SECONDS: Final = 30
_MAX_GIT_OUTPUT_BYTES: Final = 256 * 1024 * 1024
_REGULAR_BLOB_MODES: Final = frozenset({"100644", "100755"})
_TRUSTED_EVALUATOR_PATH_PAIRS: Final = (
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
    ("dda_tape_native_v1", "anomalon/omega_engine/operations/use_cases/cicd/ddc_tape_native.py"),
    ("functional_ownership_v1", "tools/check_functional_ownership.py"),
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
    ("local_ci_host", "anomalon/omega_engine/operations/infrastructure/cicd/local_ci_host.py"),
    (
        "local_ci_receipt_verifier",
        "anomalon/omega_engine/operations/entrypoints/local_ci_receipt_verifier.py",
    ),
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
    ("paper_deposit_verify_v1", "anomalon/omega_engine/operations/use_cases/cicd/paper_deposit_verify.py"),
    (
        "rule_gate_v1",
        "anomalon/omega_engine/operads/skill_operad/skill_compiler/rule_gate.py",
    ),
    ("runbook_execution_v1", "anomalon/omega_engine/operations/use_cases/cicd/runbook_execution.py"),
    (
        "rust_tautology_ratchet_v1",
        "anomalon/omega_engine/operations/infrastructure/cicd/tautology_allowlist_store.py",
    ),
    ("theory_fixture_suite_v1", "anomalon/omega_engine/operations/use_cases/cicd/theory_fixture_suite.py"),
)


class _TreeBlob:
    __slots__ = ("data", "mode", "oid", "path", "size")

    def __init__(self, *, path: str, mode: str, oid: str, size: int, data: bytes) -> None:
        self.path = path
        self.mode = mode
        self.oid = oid
        self.size = size
        self.data = data


def identity_gate_disposition(*, gate_env: str, gate_exists: bool, exit_code: int | None) -> str:
    """Deprecated pure compatibility projection for the archived PR-1978 test."""

    if gate_env == "0":
        return "SKIP"
    if not gate_exists:
        return "FAIL"
    if exit_code is None:
        return "RUN"
    return "PASS" if exit_code == 0 else "FAIL"


class _GitRepository:
    """Single replacement-blind, config-hardened Git subprocess boundary."""

    def __init__(self, requested_root: str | os.PathLike[str]) -> None:
        _refuse_git_environment_overrides(os.environ)
        root = Path(os.path.abspath(os.fspath(requested_root)))
        if not root.is_absolute() or not root.is_dir():
            raise _refuse(
                "repository root must be an existing absolute directory",
                code=LocalCiReceiptErrorCode.INVALID_PATH,
            )
        _assert_no_reparse_ancestors(root)
        self.root = root
        self.git_executable = _resolve_trusted_host_executable(
            "git",
            repository_root=root,
            search_path=True,
            tool_id="git",
        )
        observed = self.run("rev-parse", "--show-toplevel")
        try:
            observed_root = Path(observed.decode("utf-8", errors="strict").strip())
        except UnicodeError as error:
            raise _refuse("Git repository root is not strict UTF-8") from error
        if not observed_root.is_absolute() or not _same_path(root, observed_root):
            raise _refuse(
                "requested repository root is not the exact canonical Git top level",
                code=LocalCiReceiptErrorCode.INVALID_PATH,
            )
        _assert_no_reparse_ancestors(observed_root)

    def run(
        self,
        *arguments: str,
        allowed_returncodes: frozenset[int] = frozenset({0}),
        input_bytes: bytes | None = None,
    ) -> bytes:
        _refuse_git_environment_overrides(os.environ)
        command = [
            self.git_executable,
            "--no-pager",
            "--no-replace-objects",
            "-c",
            "core.attributesFile=NUL" if os.name == "nt" else "core.attributesFile=/dev/null",
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.precomposeUnicode=false",
            "-c",
            "core.untrackedCache=false",
            "-c",
            "diff.external=",
            "-C",
            str(self.root),
            *arguments,
        ]
        try:
            completed = subprocess.run(
                command,
                check=False,
                stdin=subprocess.DEVNULL if input_bytes is None else None,
                input=input_bytes,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=_base_process_environment(),
                timeout=_GIT_COMMAND_TIMEOUT_SECONDS,
            )
        except (OSError, subprocess.SubprocessError) as error:
            raise _refuse(f"Git observation failed to execute: {error}") from error
        if completed.returncode not in allowed_returncodes:
            detail = completed.stderr.decode("utf-8", errors="replace").strip()[:1000]
            raise _refuse(
                f"Git observation failed with {completed.returncode}: {detail or 'no stderr'}"
            )
        if len(completed.stdout) > _MAX_GIT_OUTPUT_BYTES:
            raise _refuse("Git observation exceeds the bounded output ceiling")
        return completed.stdout

    def assert_repository_floor(self) -> None:
        replacements = self.run("for-each-ref", "--format=%(refname)", "refs/replace")
        if replacements:
            raise _refuse("refs/replace is forbidden for local-CI observation")
        shallow = self.run("rev-parse", "--is-shallow-repository")
        if shallow != b"false\n":
            raise _refuse("shallow or ambiguous repository history is refused")
        for repository_relative in (
            "info/grafts",
            "objects/info/alternates",
            "shallow",
        ):
            raw_path = self.run(
                "rev-parse",
                "--path-format=absolute",
                "--git-path",
                repository_relative,
            )
            try:
                control_path = Path(raw_path.decode("utf-8", errors="strict").strip())
            except UnicodeError as error:
                raise _refuse("Git control path is not strict UTF-8") from error
            if not control_path.is_absolute():
                raise _refuse("Git control path did not resolve absolutely")
            _assert_no_reparse_ancestors(control_path)
            if control_path.exists() or control_path.is_symlink():
                raise _refuse(
                    f"Git history/object indirection file is refused: {repository_relative}"
                )

    def assert_clean(self) -> None:
        porcelain = self.run(
            "status",
            "--porcelain=v1",
            "-z",
            "--untracked-files=all",
        )
        if porcelain:
            raise _refuse("repository index/worktree porcelain is not exactly clean")

    def resolve_commit(self, oid: str, *, field: str) -> str:
        oid = _require_commit_oid(oid, field=field)
        value = self.run("rev-parse", "--verify", f"{oid}^{{commit}}")
        resolved = value.decode("ascii", errors="strict").strip()
        if resolved != oid:
            raise _refuse(f"{field} did not resolve to its exact commit object")
        return resolved

    def observe_head(self) -> str:
        value = self.run("rev-parse", "--verify", "HEAD^{commit}")
        observed = value.decode("ascii", errors="strict").strip()
        return _require_commit_oid(observed, field="observed HEAD")

    def observe_origin_main(self) -> str:
        value = self.run("rev-parse", "--verify", "refs/remotes/origin/main^{commit}")
        observed = value.decode("ascii", errors="strict").strip()
        return _require_commit_oid(observed, field="observed origin/main")

    def assert_base_relation(self, *, expected_main: str, expected_head: str) -> None:
        self.resolve_commit(expected_main, field="expected_main")
        self.resolve_commit(expected_head, field="expected_head")
        self.run(
            "merge-base",
            "--is-ancestor",
            expected_main,
            expected_head,
        )
        merge_bases = (
            self.run("merge-base", "--all", expected_main, expected_head)
            .decode("ascii", errors="strict")
            .splitlines()
        )
        if merge_bases != [expected_main]:
            raise _refuse("expected_main must be the sole exact merge base of expected_head")


def _open_repository(repository: str | os.PathLike[str]) -> _GitRepository:
    instance = _GitRepository(repository)
    instance.assert_repository_floor()
    return instance


def _parse_tree_entry(data: bytes, *, expected_path: str) -> tuple[str, str] | None:
    if not data:
        return None
    if not data.endswith(b"\0") or data.count(b"\0") != 1:
        raise _refuse("literal ls-tree returned an ambiguous record set")
    record = data[:-1]
    try:
        header, raw_path = record.split(b"\t", 1)
        mode_raw, kind, oid_raw = header.split(b" ")
        returned_path = raw_path.decode("utf-8", errors="strict")
        mode = mode_raw.decode("ascii", errors="strict")
        oid = oid_raw.decode("ascii", errors="strict")
    except (UnicodeError, ValueError) as error:
        raise _refuse("literal ls-tree record is malformed") from error
    if returned_path != expected_path:
        raise _refuse("literal ls-tree returned a different path")
    if kind != b"blob" or mode not in _REGULAR_BLOB_MODES:
        raise _refuse("candidate paths must resolve to regular Git blob entries")
    if _LOWER_COMMIT_OID.fullmatch(oid) is None:
        raise _refuse("tree entry object ID must be full lowercase SHA-1")
    return mode, oid


def _try_resolve_blob(
    repository: _GitRepository, revision: str, path: str
) -> tuple[str, str] | None:
    revision = _require_commit_oid(revision, field="tree revision")
    path = _normalize_repo_path(path)
    output = repository.run(
        "ls-tree",
        "-z",
        "--full-tree",
        revision,
        "--",
        f":(literal){path}",
    )
    return _parse_tree_entry(output, expected_path=path)


def resolve_blob_oid(repository: str | os.PathLike[str], revision: str, path: str) -> str:
    """Resolve one exact literal tree path to a regular blob object ID."""

    git = _open_repository(repository)
    resolved = _try_resolve_blob(git, revision, path)
    if resolved is None:
        raise _refuse("literal tree path is absent")
    return resolved[1]


def _read_blob(repository: _GitRepository, oid: str) -> tuple[int, bytes]:
    if _LOWER_COMMIT_OID.fullmatch(oid) is None:
        raise _refuse("blob object ID must be full lowercase SHA-1")
    size_raw = repository.run("cat-file", "-s", oid)
    try:
        size = int(size_raw.decode("ascii", errors="strict").strip())
    except (UnicodeError, ValueError) as error:
        raise _refuse("Git blob size is malformed") from error
    if size < 0 or size > _MAX_GIT_OUTPUT_BYTES:
        raise _refuse("Git blob size exceeds the bounded input ceiling")
    data = repository.run("cat-file", "blob", oid)
    if len(data) != size:
        raise _refuse("Git blob bytes do not match the observed object size")
    return size, data


def read_blob_by_oid(repository: str | os.PathLike[str], oid: str) -> bytes:
    """Read one already-resolved blob object without revision/path shorthand."""

    git = _open_repository(repository)
    return _read_blob(git, oid)[1]


def _tree_blob(repository: _GitRepository, revision: str, path: str) -> _TreeBlob:
    resolved = _try_resolve_blob(repository, revision, path)
    if resolved is None:
        raise _refuse(f"required tree path is absent: {path}")
    mode, oid = resolved
    size, data = _read_blob(repository, oid)
    return _TreeBlob(path=path, mode=mode, oid=oid, size=size, data=data)


def _decode_diff_path(raw: bytes) -> str:
    try:
        value = raw.decode("utf-8", errors="strict")
    except UnicodeError as error:
        raise _refuse("candidate diff contains a non-UTF-8 path") from error
    return _normalize_repo_path(value, field="candidate diff path")


def _candidate_changes(
    repository: _GitRepository, *, expected_main: str, expected_head: str
) -> tuple[tuple[str, str], ...]:
    output = repository.run(
        "diff",
        "--no-renames",
        "--no-ext-diff",
        "--no-textconv",
        "--name-status",
        "-z",
        expected_main,
        expected_head,
        "--",
    )
    if not output:
        return ()
    if not output.endswith(b"\0"):
        raise _refuse("candidate diff name-status output is not NUL terminated")
    fields = output[:-1].split(b"\0")
    if len(fields) % 2:
        raise _refuse("candidate diff name-status output is ambiguous")
    changes: list[tuple[str, str]] = []
    seen: set[str] = set()
    seen_casefold: set[str] = set()
    for index in range(0, len(fields), 2):
        try:
            status = fields[index].decode("ascii", errors="strict")
        except UnicodeError as error:
            raise _refuse("candidate diff status is malformed") from error
        if status not in {"A", "D", "M", "T"}:
            raise _refuse(f"unsupported candidate diff status: {status!r}")
        path = _decode_diff_path(fields[index + 1])
        folded = path.casefold()
        if path in seen or folded in seen_casefold:
            raise _refuse("candidate diff paths must be unique and casefold-safe")
        seen.add(path)
        seen_casefold.add(folded)
        changes.append((status, path))
    return tuple(changes)


def _tree_records(
    repository: _GitRepository, revision: str, paths: Sequence[str]
) -> dict[str, tuple[str, str]]:
    """Resolve selected literal paths from one exact, fresh tree observation."""
    revision = _require_commit_oid(revision, field="tree revision")
    requested = {_normalize_repo_path(path).encode("utf-8"): path for path in paths}
    output = repository.run("ls-tree", "-r", "-z", "--full-tree", revision)
    if output and not output.endswith(b"\0"):
        raise _refuse("tree census is not NUL terminated")
    found: dict[str, tuple[str, str]] = {}
    for record in output.split(b"\0")[:-1]:
        if b"\t" not in record:
            raise _refuse("tree census record is malformed")
        raw_path = record.split(b"\t", 1)[1]
        if raw_path not in requested:
            continue
        path = requested[raw_path]
        if path in found:
            raise _refuse("tree census contains duplicate selected paths")
        entry = _parse_tree_entry(record + b"\0", expected_path=path)
        assert entry is not None
        found[path] = entry
    return found


def _read_blob_sizes(
    repository: _GitRepository, unique: tuple[str, ...], query: bytes
) -> tuple[list[bytes], list[int]]:
    """Bind each requested object ID to a bounded blob size."""

    query = ("\n".join(unique) + "\n").encode("ascii")
    if len(query) > _MAX_GIT_OUTPUT_BYTES:
        raise _refuse("blob batch query exceeds the input ceiling")
    headers = repository.run("cat-file", "--batch-check", input_bytes=query).splitlines()
    if len(headers) != len(unique):
        raise _refuse("blob batch census has the wrong record count")
    sizes = []
    for oid, header in zip(unique, headers):
        fields = header.split(b" ")
        if len(fields) != 3 or fields[:2] != [oid.encode("ascii"), b"blob"]:
            raise _refuse("blob batch census object identity or type differs")
        try:
            size = int(fields[2])
        except ValueError as error:
            raise _refuse("blob batch size is malformed") from error
        if size < 0 or size > _MAX_GIT_OUTPUT_BYTES:
            raise _refuse("blob batch size exceeds the input ceiling")
        sizes.append(size)
    if sum(sizes) + sum(map(len, headers)) + 2 * len(headers) > _MAX_GIT_OUTPUT_BYTES:
        raise _refuse("blob batch exceeds the aggregate input ceiling")
    return headers, sizes


def _parse_blob_batch(
    output: bytes,
    *,
    unique: tuple[str, ...],
    sizes: list[int],
    headers: list[bytes],
) -> dict[str, bytes]:
    """Parse one exact Git batch response without accepting trailing bytes."""

    position = 0
    result: dict[str, bytes] = {}
    for oid, size, header in zip(unique, sizes, headers):
        prefix = header + b"\n"
        if output[position : position + len(prefix)] != prefix:
            raise _refuse("blob batch header changed after size observation")
        position += len(prefix)
        data = output[position : position + size]
        position += size
        if len(data) != size or output[position : position + 1] != b"\n":
            raise _refuse("blob batch body is truncated or unterminated")
        position += 1
        actual = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0" + data).hexdigest()
        if actual != oid:
            raise _refuse("blob batch body does not match its object ID")
        result[oid] = data
    if position != len(output):
        raise _refuse("blob batch contains unexpected trailing bytes")
    return result


def _read_blobs(repository: _GitRepository, oids: Sequence[str]) -> dict[str, bytes]:
    """Read a bounded batch, checking every header, length, OID and delimiter."""

    unique = tuple(dict.fromkeys(oids))
    if not unique:
        return {}
    if any(_LOWER_COMMIT_OID.fullmatch(oid) is None for oid in unique):
        raise _refuse("batch blob IDs must be full lowercase SHA-1")
    query = ("\n".join(unique) + "\n").encode("ascii")
    headers, sizes = _read_blob_sizes(repository, unique, query)
    output = repository.run("cat-file", "--batch", input_bytes=query)
    return _parse_blob_batch(
        output,
        unique=unique,
        sizes=sizes,
        headers=headers,
    )


def _tree_blobs(
    repository: _GitRepository, revision: str, paths: Sequence[str]
) -> dict[str, _TreeBlob]:
    records = _tree_records(repository, revision, paths)
    data = _read_blobs(repository, [oid for _, oid in records.values()])
    return {
        path: _TreeBlob(path=path, mode=mode, oid=oid, size=len(data[oid]), data=data[oid])
        for path, (mode, oid) in records.items()
    }


def _build_candidate_manifest(
    repository: _GitRepository, *, expected_main: str, expected_head: str
) -> CanonicalCandidateManifestV1:
    entries: list[CandidateManifestEntryV1] = []
    changes = _candidate_changes(
        repository, expected_main=expected_main, expected_head=expected_head
    )
    paths = [path for _, path in changes]
    base_records = _tree_records(repository, expected_main, paths)
    head_records = _tree_blobs(repository, expected_head, paths)
    for status, path in changes:
        base = base_records.get(path)
        head = head_records.get(path)
        if status == "A" and (base is not None or head is None):
            raise _refuse("added candidate path disagrees with exact tree observations")
        if status == "D" and (base is None or head is not None):
            raise _refuse("deleted candidate path disagrees with exact tree observations")
        if status in {"M", "T"} and (base is None or head is None):
            raise _refuse("changed candidate path disagrees with exact tree observations")
        if head is None:
            entries.append(
                CandidateManifestEntryV1(
                    path=path,
                    blob_oid=None,
                    content_sha256=None,
                )
            )
            continue
        mode, oid, size, data = head.mode, head.oid, head.size, head.data
        if size != len(data) or mode not in _REGULAR_BLOB_MODES:
            raise _refuse("candidate tree entry is not an exact regular blob")
        entries.append(
            CandidateManifestEntryV1(
                path=path,
                blob_oid=oid,
                content_sha256=hashlib.sha256(data).hexdigest(),
            )
        )
    entries.sort(key=lambda item: item.path.encode("utf-8"))
    return CanonicalCandidateManifestV1(
        base_oid=expected_main,
        head_oid=expected_head,
        entries=tuple(entries),
    )


def build_candidate_manifest(
    repository: str | os.PathLike[str],
    *,
    expected_main: str,
    expected_head: str,
) -> CanonicalCandidateManifestV1:
    """Measure the exact no-renames candidate delta between two commits."""

    expected_main = _require_commit_oid(expected_main, field="expected_main")
    expected_head = _require_commit_oid(expected_head, field="expected_head")
    git = _open_repository(repository)
    git.assert_base_relation(expected_main=expected_main, expected_head=expected_head)
    return _build_candidate_manifest(git, expected_main=expected_main, expected_head=expected_head)


def _anchor_path_pairs() -> tuple[tuple[str, str], ...]:
    pairs = _TRUSTED_EVALUATOR_PATH_PAIRS
    catalog_pairs = tuple(
        sorted(
            (
                (gate.gate_id, gate.route.entrypoint)
                for gate in active_gate_specs()
                if isinstance(gate.route, PythonGateRouteV1)
            ),
            key=lambda pair: pair[0].encode("utf-8"),
        )
    )
    expected_catalog_pairs = tuple(pair for pair in pairs if not pair[0].startswith("local_ci_"))
    if catalog_pairs != expected_catalog_pairs:
        raise _refuse("trusted evaluator literal tuple differs from active catalog")
    names = tuple(name for name, _ in pairs)
    if len(names) != len(set(names)):
        raise _refuse("evaluator anchor names must be exact and unique")
    if len(pairs) != 23:
        raise _refuse("trusted evaluator baseline must contain exactly twenty-three anchors")
    return pairs


def _build_evaluator_anchors(
    repository: _GitRepository, *, expected_head: str
) -> tuple[TrustedEvaluatorAnchorV1, ...]:
    anchors: list[TrustedEvaluatorAnchorV1] = []
    for name, path in _anchor_path_pairs():
        tree = _tree_blob(repository, expected_head, path)
        anchors.append(
            TrustedEvaluatorAnchorV1(
                name=name,
                path=path,
                blob_oid=tree.oid,
                content_sha256=hashlib.sha256(tree.data).hexdigest(),
            )
        )
    return tuple(anchors)


def derive_trusted_evaluator_baseline(
    trusted_repository: str | os.PathLike[str],
    *,
    trusted_head: str,
) -> tuple[TrustedEvaluatorAnchorV1, ...]:
    """Derive the ordered twenty-one-anchor baseline from exact trusted-HEAD blobs."""

    expected_head = _require_commit_oid(trusted_head, field="trusted_head")
    repository = _open_repository(trusted_repository)
    repository.assert_clean()
    if repository.observe_head() != expected_head:
        raise _refuse("trusted repository HEAD does not equal trusted_head")
    repository.resolve_commit(expected_head, field="trusted_head")
    return _build_evaluator_anchors(repository, expected_head=expected_head)


def validate_candidate_evaluator_anchors(
    candidate_repository: str | os.PathLike[str],
    *,
    candidate_head: str,
    trusted_baseline: tuple[TrustedEvaluatorAnchorV1, ...],
) -> tuple[TrustedEvaluatorAnchorV1, ...]:
    """Require candidate tree objects to equal the ordered trusted baseline."""

    expected_head = _require_commit_oid(candidate_head, field="candidate_head")
    if type(trusted_baseline) is not tuple or len(trusted_baseline) != 23:
        raise _refuse("trusted evaluator baseline must be an exact twenty-three-item tuple")
    repository = _open_repository(candidate_repository)
    repository.assert_clean()
    if repository.observe_head() != expected_head:
        raise _refuse("candidate repository HEAD does not equal candidate_head")
    observed = _build_evaluator_anchors(repository, expected_head=expected_head)
    if observed != trusted_baseline:
        raise _refuse("candidate evaluator anchors do not equal trusted-HEAD baseline")
    for anchor in observed:
        tree = _tree_blob(repository, expected_head, anchor.path)
        worktree_data = _read_exact_worktree_file(repository.root, anchor.path)
        if len(worktree_data) != tree.size or worktree_data != tree.data:
            raise _refuse(f"candidate evaluator worktree differs from Git blob: {anchor.path}")
    return observed


def _worktree_path(root: Path, relative: str) -> Path:
    relative = _normalize_repo_path(relative)
    target = Path(os.path.abspath(root.joinpath(*PurePosixPath(relative).parts)))
    if not _inside_root(root, target) or target == root:
        raise _refuse(
            f"repository path escapes the canonical root: {relative}",
            code=LocalCiReceiptErrorCode.INVALID_PATH,
        )
    _assert_no_reparse_ancestors(target)
    return target


def _read_exact_worktree_file(root: Path, relative: str) -> bytes:
    target = _worktree_path(root, relative)
    try:
        metadata = target.stat()
        if not stat.S_ISREG(metadata.st_mode):
            raise _refuse(f"worktree path is not a regular file: {relative}")
        before_size = metadata.st_size
        data = target.read_bytes()
        after = target.stat()
    except OSError as error:
        raise _refuse(
            f"cannot read exact worktree file {relative}: {error}",
            code=LocalCiReceiptErrorCode.IO_ERROR,
        ) from error
    if before_size != len(data) or after.st_size != len(data):
        raise _refuse(f"worktree file changed while being observed: {relative}")
    _assert_no_reparse_ancestors(target)
    return data


def _assert_manifest_worktree_bindings(
    root: Path,
    *,
    manifest: CanonicalCandidateManifestV1,
    observed: dict[str, _TreeBlob],
) -> None:
    for entry in manifest.entries:
        target = _worktree_path(root, entry.path)
        if entry.blob_oid is None:
            if target.exists() or target.is_symlink():
                raise _refuse(f"candidate tombstone exists in worktree: {entry.path}")
            continue
        tree = observed[entry.path]
        if tree.oid != entry.blob_oid:
            raise _refuse(f"candidate manifest blob drift: {entry.path}")
        digest = hashlib.sha256(tree.data).hexdigest()
        if digest != entry.content_sha256:
            raise _refuse(f"candidate manifest hash drift: {entry.path}")
        worktree_data = _read_exact_worktree_file(root, entry.path)
        if len(worktree_data) != tree.size or worktree_data != tree.data:
            raise _refuse(f"candidate worktree bytes differ from Git blob: {entry.path}")


def _assert_anchor_worktree_bindings(
    root: Path,
    *,
    anchors: tuple[TrustedEvaluatorAnchorV1, ...],
    observed: dict[str, _TreeBlob],
) -> None:
    for anchor in anchors:
        tree = observed[anchor.path]
        if tree.oid != anchor.blob_oid:
            raise _refuse(f"evaluator anchor object drift: {anchor.path}")
        digest = hashlib.sha256(tree.data).hexdigest()
        if digest != anchor.content_sha256:
            raise _refuse(f"evaluator anchor hash drift: {anchor.path}")
        worktree_data = _read_exact_worktree_file(root, anchor.path)
        if len(worktree_data) != tree.size or worktree_data != tree.data:
            raise _refuse(f"evaluator worktree bytes differ from Git blob: {anchor.path}")


def _assert_gate_workdirs(repository: _GitRepository) -> None:
    root = repository.root
    for gate in active_gate_specs():
        cwd = repository.root if gate.cwd == "." else _worktree_path(root, gate.cwd)
        _assert_no_reparse_ancestors(cwd)
        if not cwd.is_dir():
            raise _refuse(f"gate cwd is not an exact directory: {gate.cwd}")


def _assert_worktree_bindings(
    repository: _GitRepository,
    *,
    manifest: CanonicalCandidateManifestV1,
    anchors: tuple[TrustedEvaluatorAnchorV1, ...],
) -> None:
    root = repository.root
    paths = [entry.path for entry in manifest.entries if entry.blob_oid is not None]
    paths.extend(anchor.path for anchor in anchors)
    observed = _tree_blobs(repository, manifest.head_oid, paths)
    for path in paths:
        if path not in observed:
            raise _refuse(f"required tree path is absent: {path}")
    _assert_manifest_worktree_bindings(root, manifest=manifest, observed=observed)
    _assert_anchor_worktree_bindings(root, anchors=anchors, observed=observed)
    _assert_gate_workdirs(repository)
