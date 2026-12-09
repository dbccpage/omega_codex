"""Build the exact-Git Symbol Game adversarial attack-surface census.

The census is a pre-change snapshot.  It reads tree entries and blob bytes from
one named commit; it never treats the ambient working tree as evidence.  The
result is an inventory and attack queue with ``AuthorityEffect: None``.  It is
not a build receipt, a test receipt, or a security certification.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Any, Mapping, Sequence

SCHEMA = "omega.symbol_game.attack-surface.v1"
GENERATOR_VERSION = "1.1.0"
AUTHORITY_EFFECT = "None"
MANIFEST_SEMANTICS = (
    "Pinned pre-change Git-object inventory and planned attack queue; "
    "not build, test, security, or promotion evidence."
)
DEFAULT_MANIFEST = (
    "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/"
    "symbol_game_attack_surface_20260903.jsonl"
)
_RETIRED_EVIDENCE_PREFIX = "anomalon/omega_engine/operations/evidence/"
_HISTORICAL_RECEIPT_PREFIX = (
    "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/"
)

PRIMARY_SCOPES: tuple[tuple[str, str], ...] = (
    ("governance", "omega_engine_governance"),
    ("python_symbol_game", "anomalon/omega_engine/pfp"),
    ("rust_runtime", "omega_engine/crates_rs/omega_symbol_game_runtime"),
    ("rust_host", "omega_engine/crates_rs/omega_symbol_game"),
    ("legacy_symbol_game", "omega_engine/crates/symbol_game"),
)

REFERENCE_MARKERS: tuple[str, ...] = (
    "anomalon/omega_engine/pfp",
    "omega_symbol_game_runtime",
    "omega_symbol_game",
    "omega_engine/crates/symbol_game",
    "omega_engine\\crates\\symbol_game",
    "SymbolGame",
    "Symbol Game",
    "symbol-game",
    "symbol_game",
    "SYMGAM",
    "symgam",
)

LEGACY_MARKERS = frozenset(
    {"omega_engine/crates/symbol_game", "omega_engine\\crates\\symbol_game"}
)

_HEX40 = re.compile(r"^[0-9a-f]{40}$")
_HEX64 = re.compile(r"^[0-9a-f]{64}$")
_PY_IDENTIFIER = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_REPOSITORY_PATH = re.compile(
    r"(?<![A-Za-z0-9_.-])"
    r"((?:\.\.?[\\/])*(?:[A-Za-z0-9_.?*{}\[\]-]+[\\/])+"
    r"[A-Za-z0-9_.?*{}\[\]@+-]+)"
)
_RUST_INCLUDE = re.compile(
    r"\b(include|include_str|include_bytes)!\s*\(\s*\"([^\"\r\n]+)\"\s*\)"
)
_RUST_MODULE = re.compile(
    r"(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+"
    r"([A-Za-z_][A-Za-z0-9_]*)\s*;"
)
_RUST_PATH_MODULE = re.compile(
    r"(?ms)#\s*\[\s*path\s*=\s*\"([^\"\r\n]+)\"\s*\]"
    r"(?:\s*#\s*\[[^\]]+\])*\s*"
    r"(?:pub(?:\([^)]*\))?\s+)?mod\s+"
    r"([A-Za-z_][A-Za-z0-9_]*)\s*;"
)


class CensusError(RuntimeError):
    """The census could not make the exact claim requested of it."""


@dataclass(frozen=True, slots=True)
class TreeEntry:
    """One non-directory entry returned by ``git ls-tree``."""

    path: str
    mode: str
    object_type: str
    oid: str
    byte_count: int | None


@dataclass(frozen=True, slots=True)
class ImportSpec:
    """A Python import before repository-path resolution."""

    module: str
    level: int = 0
    names: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class Manifest:
    """Header plus path-sorted file records."""

    header: Mapping[str, Any]
    files: tuple[Mapping[str, Any], ...]


def _git(
    root: Path,
    args: Sequence[str],
    *,
    input_bytes: bytes | None = None,
    allowed_codes: frozenset[int] = frozenset({0}),
) -> bytes:
    completed = subprocess.run(
        ["git", *args],
        cwd=root,
        input=input_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if completed.returncode not in allowed_codes:
        detail = completed.stderr.decode("utf-8", errors="replace").strip()
        raise CensusError(
            f"git {' '.join(args)} failed with {completed.returncode}: {detail}"
        )
    return completed.stdout


def _git_text(root: Path, args: Sequence[str]) -> str:
    return _git(root, args).decode("utf-8", errors="strict").strip()


def resolve_commit(root: Path, revision: str) -> str:
    """Resolve ``revision`` to one exact commit SHA or refuse."""

    if type(revision) is not str or not revision.strip():
        raise CensusError("baseline revision must be a normalized nonempty string")
    try:
        resolved = _git_text(root, ["rev-parse", "--verify", f"{revision}^{{commit}}"])
    except CensusError as exc:
        raise CensusError(f"baseline commit is missing: {revision}") from exc
    if _HEX40.fullmatch(resolved) is None:
        raise CensusError(f"baseline did not resolve to a SHA-1 commit: {resolved!r}")
    return resolved


def _tree_sha(root: Path, commit: str) -> str:
    tree = _git_text(root, ["rev-parse", f"{commit}^{{tree}}"])
    if _HEX40.fullmatch(tree) is None:
        raise CensusError(f"baseline tree is not a SHA-1 object id: {tree!r}")
    return tree


def _tree_entries(root: Path, commit: str) -> dict[str, TreeEntry]:
    """Return the full tracked tree using a NUL-delimited Git query."""

    raw = _git(root, ["ls-tree", "-r", "-z", "--full-tree", "--long", commit])
    result: dict[str, TreeEntry] = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        try:
            metadata, path_bytes = record.split(b"\t", 1)
            mode_b, type_b, oid_b, size_b = metadata.split()
            path = path_bytes.decode("utf-8", errors="strict")
            mode = mode_b.decode("ascii")
            object_type = type_b.decode("ascii")
            oid = oid_b.decode("ascii")
            byte_count = None if size_b == b"-" else int(size_b)
        except (UnicodeDecodeError, ValueError) as exc:
            raise CensusError("git ls-tree emitted an unparseable record") from exc
        if path in result:
            raise CensusError(f"duplicate path in Git tree: {path}")
        result[path] = TreeEntry(path, mode, object_type, oid, byte_count)
    if not result:
        raise CensusError("baseline Git tree is empty")
    return result


class _BatchBlobReader:
    """Read exact blob bytes through one ``git cat-file --batch`` process."""

    def __init__(self, root: Path) -> None:
        self._process = subprocess.Popen(
            ["git", "cat-file", "--batch"],
            cwd=root,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )

    def __enter__(self) -> _BatchBlobReader:
        return self

    def read(self, oid: str) -> bytes:
        stdin = self._process.stdin
        stdout = self._process.stdout
        if stdin is None or stdout is None:
            raise CensusError("git cat-file pipes are unavailable")
        stdin.write(oid.encode("ascii") + b"\n")
        stdin.flush()
        header = stdout.readline()
        if not header:
            raise CensusError(f"git cat-file ended before returning {oid}")
        fields = header.rstrip(b"\n").split()
        if len(fields) == 2 and fields[1] == b"missing":
            raise CensusError(f"Git blob is missing: {oid}")
        if len(fields) != 3:
            raise CensusError(f"git cat-file returned a bad header for {oid}")
        actual_oid, object_type, size_text = fields
        if actual_oid.decode("ascii") != oid or object_type != b"blob":
            raise CensusError(f"Git object {oid} is not the requested blob")
        size = int(size_text)
        data = stdout.read(size)
        terminator = stdout.read(1)
        if len(data) != size or terminator != b"\n":
            raise CensusError(f"git cat-file truncated blob {oid}")
        return data

    def __exit__(self, exc_type: object, exc: object, traceback: object) -> None:
        stdin = self._process.stdin
        if stdin is not None:
            stdin.close()
        try:
            return_code = self._process.wait(timeout=30)
        except subprocess.TimeoutExpired as wait_exc:
            self._process.kill()
            self._process.wait()
            if exc is None:
                raise CensusError("git cat-file did not terminate") from wait_exc
            return
        if return_code != 0 and exc is None:
            stderr = self._process.stderr
            detail = (
                stderr.read().decode("utf-8", errors="replace").strip()
                if stderr is not None
                else ""
            )
            raise CensusError(f"git cat-file failed with {return_code}: {detail}")




def _role(path: str) -> str:
    pure = PurePosixPath(path)
    parts = set(pure.parts)
    name = pure.name.lower()
    suffix = pure.suffix.lower()
    if "tests" in parts or "_tests_unit" in parts or name.startswith("test_"):
        return "test"
    if path.startswith(".github/workflows/"):
        return "workflow"
    if path.startswith("omega_engine_governance/contracts/") or name.endswith(
        ".contract.yaml"
    ):
        return "contract_or_packet"
    if "/evidence/" in f"/{path}" or "/pinned/" in f"/{path}" or any(
        token in name for token in ("manifest", "census", "golden", "receipt")
    ):
        return "generated_or_content_addressed_artifact"
    if suffix == ".jsonl" or "papers_top25" in parts or "anomalon_councils" in parts:
        return "corpus"
    if suffix in {".py", ".rs", ".js", ".ts", ".ps1", ".sh"}:
        return "source"
    if suffix == ".md" or "_docs" in parts or "_design_docs" in parts:
        return "documentation"
    if suffix in {".json", ".yaml", ".yml", ".toml", ".sql", ".tsv"}:
        return "configuration_or_schema"
    return "repository_artifact"


_ROLE_ATTACK_LANES: Mapping[str, tuple[str, ...]] = {
    "test": ("test-discrimination", "silent-skip", "mutation-witness"),
    "workflow": ("gate-execution", "path-trigger", "result-accounting"),
    "contract_or_packet": (
        "schema-and-type-contract",
        "producer-consumer-wiring",
        "negative-packet",
    ),
    "generated_or_content_addressed_artifact": (
        "shipped-copy-custody",
        "regeneration-drift",
        "independent-replay",
    ),
    "corpus": ("corpus-custody", "parser-boundary", "hostile-text"),
    "source": ("type-boundary", "call-path", "decisive-mutation"),
    "documentation": ("claim-scope", "staleness", "reference-integrity"),
    "configuration_or_schema": (
        "closed-vocabulary",
        "unknown-field",
        "consumer-wiring",
    ),
    "repository_artifact": ("custody", "consumer-wiring"),
}


def _legacy_classification(path: str, role: str) -> str | None:
    if role in {"documentation", "corpus"} and (
        path.startswith("_ooutwire/")
        or path.startswith("runs/")
        or "/_docs/" in f"/{path}"
        or "/_design_docs/" in f"/{path}"
    ):
        return "HISTORICAL_OR_PROVENANCE_REVIEW"
    return "LIVE_REFERENCE_REVIEW"


def _disposition(path: str, role: str, markers: set[str]) -> str:
    if markers & LEGACY_MARKERS:
        return _legacy_classification(path, role) or "LIVE_REFERENCE_REVIEW"
    return "PLANNED_ATTACK"


def _canonical_line(value: Mapping[str, Any]) -> bytes:
    return (
        json.dumps(
            dict(value),
            ensure_ascii=False,
            allow_nan=False,
            sort_keys=True,
            separators=(",", ":"),
        )
        + "\n"
    ).encode("utf-8")


def render_manifest(manifest: Manifest) -> bytes:
    validate_manifest(manifest)
    chunks = [_canonical_line(manifest.header)]
    chunks.extend(_canonical_line(record) for record in manifest.files)
    return b"".join(chunks)


def _parse_manifest_bytes(data: bytes) -> Manifest:
    if data.startswith(b"\xef\xbb\xbf"):
        raise CensusError("manifest must be UTF-8 without BOM")
    records: list[Mapping[str, Any]] = []
    for line_number, line in enumerate(data.splitlines(), start=1):
        if not line:
            raise CensusError(f"manifest contains a blank line at {line_number}")
        try:
            value = json.loads(line.decode("utf-8", errors="strict"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise CensusError(f"manifest line {line_number} is invalid JSON") from exc
        if type(value) is not dict:
            raise CensusError(f"manifest line {line_number} is not an object")
        records.append(value)
    if not records or records[0].get("record_type") != "header":
        raise CensusError("manifest requires one leading header record")
    manifest = Manifest(records[0], tuple(records[1:]))
    validate_manifest(manifest)
    return manifest


def load_manifest(path: Path) -> Manifest:
    if not path.is_file():
        raise CensusError(f"shipped manifest is missing: {path}")
    return _parse_manifest_bytes(path.read_bytes())


from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface_graphs import (
    _decode_python,  # noqa: F401
    _imports_from_ast,  # noqa: F401
    _is_under,  # noqa: F401
    _module_aliases,  # noqa: F401
    _resolve_import_module,  # noqa: F401
)
from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface_manifest import (
    build_manifest,
    validate_manifest,
)


def write_manifest(root: Path, revision: str, path: Path) -> Manifest:
    manifest = build_manifest(root, revision)
    destination = path if path.is_absolute() else root / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(render_manifest(manifest))
    return manifest


def resolve_manifest_path(root: Path, path: Path) -> Path:
    """Resolve a manifest path without reviving the retired receipt output root.

    The exact legacy prefix remains accepted only for the checked-in CI command
    while that workflow is retired separately. It is mapped to its immutable
    historical custody record and is never used as a live receipt destination.
    """

    if path.is_absolute():
        return path
    destination = root / path
    if destination.exists():
        return destination
    rendered = path.as_posix()
    if rendered.startswith(_RETIRED_EVIDENCE_PREFIX):
        return root / (
            _HISTORICAL_RECEIPT_PREFIX
            + rendered.removeprefix(_RETIRED_EVIDENCE_PREFIX)
        )
    return destination


def check_manifest(root: Path, path: Path) -> Manifest:
    destination = resolve_manifest_path(root, path)
    shipped_bytes = destination.read_bytes() if destination.is_file() else b""
    shipped = load_manifest(destination)
    revision = str(shipped.header["baseline_commit"])
    rebuilt = build_manifest(root, revision)
    rebuilt_bytes = render_manifest(rebuilt)
    if shipped_bytes != rebuilt_bytes:
        raise CensusError(
            "shipped attack-surface manifest is stale or non-canonical; "
            f"regenerate it from {revision}"
        )
    return rebuilt


def _summary(manifest: Manifest) -> str:
    counts = manifest.header["counts"]
    scopes = manifest.header["scope_counts"]
    return (
        f"baseline={manifest.header['baseline_commit']} "
        f"tree={manifest.header['baseline_tree']} "
        f"included={counts['included_files']} of {counts['tracked_files']} "
        f"governance={scopes['governance']} "
        f"python_symbol_game={scopes['python_symbol_game']} "
        f"rust_runtime={scopes['rust_runtime']} rust_host={scopes['rust_host']} "
        f"legacy_root={scopes['legacy_symbol_game']} "
        f"legacy_refs={counts['legacy_reference_files']} "
        f"AuthorityEffect={AUTHORITY_EFFECT}"
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="symbol_game_attack_surface",
        description="Generate or verify the pinned Symbol Game attack-surface census.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[3],
        help="repository root (defaults to the root containing this script)",
    )
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--write", type=Path, metavar="PATH")
    action.add_argument("--check", type=Path, metavar="PATH")
    parser.add_argument(
        "--baseline",
        help=(
            "commit-ish to inventory; required with --write and forbidden "
            "with --check"
        ),
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()
    try:
        if args.write is not None:
            if args.baseline is None:
                raise CensusError("--baseline is required with --write")
            manifest = write_manifest(root, args.baseline, args.write)
        else:
            if args.baseline is not None:
                raise CensusError(
                    "--check reads the pinned baseline from the manifest; "
                    "do not supply --baseline"
                )
            manifest = check_manifest(root, args.check)
    except (CensusError, OSError) as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        print(f"AuthorityEffect: {AUTHORITY_EFFECT}", file=sys.stderr)
        return 2
    print(_summary(manifest))
    return 0


__all__ = [
    "AUTHORITY_EFFECT",
    "CensusError",
    "DEFAULT_MANIFEST",
    "GENERATOR_VERSION",
    "Manifest",
    "PRIMARY_SCOPES",
    "REFERENCE_MARKERS",
    "SCHEMA",
    "build_manifest",
    "check_manifest",
    "load_manifest",
    "main",
    "render_manifest",
    "resolve_manifest_path",
    "resolve_commit",
    "validate_manifest",
    "write_manifest",
]


if __name__ == "__main__":
    raise SystemExit(main())
