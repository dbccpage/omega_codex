"""Enumerate the M0 campaign from one pinned Git commit.

This is a byte inventory and a static dependency queue. An integrity pass does
not discharge behavioral review, provider safety, ownership, migration, test,
or build obligations. No code from the inventoried commit is executed.

The existing Symbol Game census supplies the NUL-delimited tree reader, batch
blob reader, and Python/Cargo/Rust/literal-path dependency closure. This module
widens its selection and records the limits of that evidence explicitly.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any, Iterable, Mapping, Sequence

import tomllib

from anomalon.omega_engine.operations.use_cases.verification import (
    symbol_game_attack_surface as _surface,
)
from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface import (
    CensusError,
    Manifest,
)

SCHEMA = "omega.campaign.census.v1"
GENERATOR_VERSION = "1.0.0"
AUTHORITY_EFFECT = "None"
MANIFEST_SEMANTICS = (
    "M0 pinned Git-object inventory and static dependency closure only; "
    "behavioral review, ownership approval, provider safety, migration, builds, "
    "tests, and promotion remain unproved."
)
RUST_WORKSPACE_PREFIX = "omega_engine/crates_rs"
LEGACY_CRATES_PREFIX = "omega_engine/crates"
BASE_SCOPES = (
    *_surface.PRIMARY_SCOPES,
    ("legacy_crates", LEGACY_CRATES_PREFIX),
    ("rust_workspace", RUST_WORKSPACE_PREFIX),
    ("woland", "omega_engine_woland"),
    ("oewas", "anomalon/omega_engine/operads"),
    ("oeos", "anomalon/omega_engine/os"),
    ("oears", "omega_engine_agentic_research_swarm"),
    ("providers", "omega_engine_providers"),
    ("bulgakov", "omega_engine_bulgakov"),
    ("agent_governance", ".agents"),
    ("claude_governance", ".claude"),
    ("codex_governance", ".codex"),
    ("workflows", ".github/workflows"),
)
_PROVIDER_COMPONENT = re.compile(r"(?:^|[_-])providers?(?:$|[_.-])", re.I)
_EVIDENCE_STATE = "PINNED_GIT_INVENTORY_ONLY"
_REVIEW_STATE = "PENDING"
_OWNER_SEMANTICS = "Path-derived review routing only; no accepted ownership claim."
_COVERAGE_STATE = "DECLARED_SEEDS_AND_STATIC_CLOSURE_ENUMERATED"
_FINDING_DETAILS = {
    "BEHAVIORAL_REVIEW_PENDING": (
        "Each enumerated file still requires applicable behavioral or claim review."
    ),
    "STATIC_DEPENDENCY_LIMITS": (
        "Closure follows repository Python imports (including literal dynamic "
        "imports), Cargo path and declared workspace bindings, Rust module/include "
        "literals, and explicit text paths. Constructed paths, runtime imports, "
        "third-party dependencies, and generated runtime graphs are not resolved."
    ),
    "OWNERSHIP_REVIEW_PENDING": _OWNER_SEMANTICS,
    "EXTERNAL_RUST_MIGRATION_PENDING": (
        "Every Rust file outside omega_engine/crates_rs is inventoried; migration, "
        "retention, or archival requires a separate reviewed disposition."
    ),
    "LEGACY_CRATES_REVIEW_PENDING": (
        "Legacy crate files remain pending review; location is not evidence of "
        "equivalence, active use, retirement, or permission to delete."
    ),
    "PROVIDER_BOUNDARY_REVIEW_PENDING": (
        "Provider directories and named provider files are discovered from pinned "
        "paths. Their static closure does not establish live-call safety."
    ),
    "CARGO_MEMBERSHIP_STATIC_ONLY": (
        "Workspace counts resolve declared member patterns from Git manifests. "
        "Cargo metadata, automatic path-dependency membership, feature resolution, "
        "and compilation were not executed."
    ),
    "PRIMARY_SCOPE_ABSENT": (
        "One or more declared primary scopes have zero files at this baseline; "
        "absence remains visible and is not a discharged review obligation."
    ),
}


def _ordered(values: Iterable[str]) -> list[str]:
    return sorted(values, key=lambda value: value.encode("utf-8"))


def _provider_prefixes(paths: Iterable[str]) -> tuple[str, ...]:
    prefixes: set[str] = set()
    for path in paths:
        parts = path.split("/")
        for index, part in enumerate(parts[:-1]):
            if _PROVIDER_COMPONENT.search(part):
                prefixes.add("/".join(parts[: index + 1]))
    return tuple(_ordered(prefixes))


def _scopes(paths: Iterable[str]) -> tuple[tuple[str, str], ...]:
    scopes = [*BASE_SCOPES]
    scopes.extend(
        (f"provider:{prefix}", prefix) for prefix in _provider_prefixes(paths)
    )
    return tuple(sorted(scopes, key=lambda row: (row[1].encode("utf-8"), row[0])))


def _extra_seeds(paths: Iterable[str]) -> tuple[str, ...]:
    return tuple(
        _ordered(
            path
            for path in paths
            if path.endswith(".rs")
            or PurePosixPath(path).name == "Cargo.toml"
            or _PROVIDER_COMPONENT.search(PurePosixPath(path).name)
        )
    )


def _is_external_rust(path: str) -> bool:
    return path.endswith(".rs") and not _surface._is_under(
        path, RUST_WORKSPACE_PREFIX
    )


def _is_provider(path: str, provider_prefixes: Sequence[str]) -> bool:
    return bool(_PROVIDER_COMPONENT.search(PurePosixPath(path).name)) or any(
        _surface._is_under(path, prefix) for prefix in provider_prefixes
    )


def _owner(path: str, scopes: Sequence[tuple[str, str]]) -> str:
    matching = [
        (name, prefix)
        for name, prefix in scopes
        if _surface._is_under(path, prefix)
    ]
    if matching:
        return max(matching, key=lambda row: len(row[1]))[0]
    return f"dependency:{path.split('/', 1)[0]}"


def _migration_disposition(path: str) -> str:
    if _is_external_rust(path):
        return "UNDECIDED_EXTERNAL_RUST"
    if _surface._is_under(path, LEGACY_CRATES_PREFIX):
        return "UNDECIDED_LEGACY_CRATES"
    return "NOT_ASSESSED_BY_CENSUS"


def _file_findings(path: str, provider_prefixes: Sequence[str]) -> list[str]:
    findings = {"BEHAVIORAL_REVIEW_PENDING"}
    if _is_external_rust(path):
        findings.add("EXTERNAL_RUST_MIGRATION_PENDING")
    if _surface._is_under(path, LEGACY_CRATES_PREFIX):
        findings.add("LEGACY_CRATES_REVIEW_PENDING")
    if _is_provider(path, provider_prefixes):
        findings.add("PROVIDER_BOUNDARY_REVIEW_PENDING")
    return sorted(findings)


def _workspace_inventory(
    root: Path,
    entries: Mapping[str, _surface.TreeEntry],
    records: Mapping[str, Mapping[str, Any]],
) -> list[dict[str, Any]]:
    """Count declared workspace members using the shared Cargo graph's edges."""

    workspaces: list[dict[str, Any]] = []
    cargo_paths = _ordered(
        path for path in entries if PurePosixPath(path).name == "Cargo.toml"
    )
    with _surface._BatchBlobReader(root) as reader:
        for path in cargo_paths:
            try:
                wire = tomllib.loads(reader.read(entries[path].oid).decode("utf-8"))
            except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
                raise CensusError(f"Cargo manifest cannot be parsed: {path}") from exc
            workspace = wire.get("workspace")
            if not isinstance(workspace, dict):
                continue
            patterns = workspace.get("members", [])
            excludes = workspace.get("exclude", [])
            if not isinstance(patterns, list) or any(
                type(value) is not str for value in patterns
            ):
                raise CensusError(f"Cargo workspace members are invalid: {path}")
            if not isinstance(excludes, list) or any(
                type(value) is not str for value in excludes
            ):
                raise CensusError(f"Cargo workspace excludes are invalid: {path}")
            resolved = _ordered(
                edge["target"]
                for edge in records[path]["dependency_edges"]
                if edge["kind"] == "cargo_workspace_member"
            )
            workspaces.append(
                {
                    "manifest_path": path,
                    "declared_member_pattern_count": len(patterns),
                    "declared_member_patterns": _ordered(set(patterns)),
                    "exclude_patterns": _ordered(set(excludes)),
                    "resolved_declared_member_count": len(resolved),
                    "resolved_declared_member_paths": resolved,
                    "root_package_present": isinstance(wire.get("package"), dict),
                    "effective_cargo_membership_state": "NOT_EVALUATED",
                }
            )
    return workspaces


def _campaign_counts(
    records: Sequence[Mapping[str, Any]],
    provider_prefixes: Sequence[str],
    workspaces: Sequence[Mapping[str, Any]],
) -> dict[str, int]:
    paths = [record["path"] for record in records]
    return {
        "repository_rust_files": sum(path.endswith(".rs") for path in paths),
        "external_rust_files": sum(_is_external_rust(path) for path in paths),
        "workspace_rust_files": sum(
            path.endswith(".rs") and _surface._is_under(path, RUST_WORKSPACE_PREFIX)
            for path in paths
        ),
        "rust_workspace_files": sum(
            _surface._is_under(path, RUST_WORKSPACE_PREFIX) for path in paths
        ),
        "legacy_crate_files": sum(
            _surface._is_under(path, LEGACY_CRATES_PREFIX) for path in paths
        ),
        "provider_files": sum(
            _is_provider(path, provider_prefixes) for path in paths
        ),
        "cargo_manifest_files": sum(
            PurePosixPath(path).name == "Cargo.toml" for path in paths
        ),
        "cargo_workspace_manifests": len(workspaces),
    }


def _findings(
    records: Sequence[Mapping[str, Any]],
    scope_counts: Mapping[str, int],
    workspaces: Sequence[Mapping[str, Any]],
) -> list[dict[str, Any]]:
    counts: Counter[str] = Counter(
        finding for record in records for finding in record["finding_ids"]
    )
    counts["STATIC_DEPENDENCY_LIMITS"] = len(records)
    counts["OWNERSHIP_REVIEW_PENDING"] = len(records)
    if workspaces:
        counts["CARGO_MEMBERSHIP_STATIC_ONLY"] = len(workspaces)
    absent = sum(count == 0 for count in scope_counts.values())
    if absent:
        counts["PRIMARY_SCOPE_ABSENT"] = absent
    return [
        {
            "finding_id": finding,
            "state": "OPEN",
            "affected_count": counts[finding],
            "detail": _FINDING_DETAILS[finding],
        }
        for finding in sorted(counts)
    ]


def build_manifest(root: Path, revision: str) -> Manifest:
    """Build a deterministic campaign census from committed bytes only."""

    root = root.resolve()
    commit = _surface.resolve_commit(root, revision)
    entries = _surface._tree_entries(root, commit)
    scopes = _scopes(entries)
    seeds = _extra_seeds(entries)
    source = _surface.build_manifest(
        root, commit, primary_scopes=scopes, extra_seed_paths=seeds
    )
    provider_prefixes = _provider_prefixes(entries)
    records = []
    for original in source.files:
        record = dict(original)
        path = record["path"]
        record.update(
            schema=SCHEMA,
            owner=_owner(path, scopes),
            evidence_state=_EVIDENCE_STATE,
            behavioral_review_state=_REVIEW_STATE,
            migration_disposition=_migration_disposition(path),
            finding_ids=_file_findings(path, provider_prefixes),
        )
        records.append(record)
    by_path = {record["path"]: record for record in records}
    workspaces = _workspace_inventory(root, entries, by_path)
    counts = _campaign_counts(records, provider_prefixes, workspaces)
    # The denominator is independently enumerated from Git, never inferred from
    # the output rows that could have silently dropped an external Rust file.
    rust_paths = {path for path in entries if path.endswith(".rs")}
    recorded_rust_paths = {path for path in by_path if path.endswith(".rs")}
    if rust_paths != recorded_rust_paths:
        raise CensusError("campaign census omitted repository Rust files")
    for name, prefix in scopes:
        if {path for path in entries if _surface._is_under(path, prefix)} != {
            path for path in by_path if _surface._is_under(path, prefix)
        }:
            raise CensusError(f"campaign census omitted primary scope files: {name}")
    header = dict(source.header)
    header.update(
        schema=SCHEMA,
        generator_version=GENERATOR_VERSION,
        dependency_generator_version=_surface.GENERATOR_VERSION,
        manifest_semantics=MANIFEST_SEMANTICS,
        evidence_state=_EVIDENCE_STATE,
        behavioral_review_state=_REVIEW_STATE,
        coverage_state=_COVERAGE_STATE,
        owner_semantics=_OWNER_SEMANTICS,
        provider_prefixes=list(provider_prefixes),
        scope_states={
            name: "PRESENT" if count else "ABSENT_AT_BASELINE"
            for name, count in source.header["scope_counts"].items()
        },
        campaign_counts=counts,
        cargo_workspaces=workspaces,
        workspace_member_counts={
            row["manifest_path"]: row["resolved_declared_member_count"]
            for row in workspaces
        },
        findings=_findings(records, source.header["scope_counts"], workspaces),
    )
    manifest = Manifest(header, tuple(records))
    validate_manifest(manifest)
    return manifest


def _validate_workspace_patterns(row: Mapping[str, Any], path: str) -> None:
    for field in (
        "declared_member_patterns",
        "exclude_patterns",
        "resolved_declared_member_paths",
    ):
        values = row.get(field)
        if type(values) is not list or any(type(value) is not str for value in values):
            raise CensusError(f"campaign workspace {field} is invalid: {path}")
        if values != _ordered(set(values)):
            raise CensusError(f"campaign workspace {field} is not canonical: {path}")


def _validate_workspace_members(
    row: Mapping[str, Any], path: str, by_path: Mapping[str, Mapping[str, Any]]
) -> None:
    resolved = row["resolved_declared_member_paths"]
    expected = _ordered(
        edge["target"]
        for edge in by_path[path]["dependency_edges"]
        if edge["kind"] == "cargo_workspace_member"
    )
    if resolved != expected or any(target not in by_path for target in resolved):
        raise CensusError(f"campaign workspace member edges disagree: {path}")
    if (
        type(row.get("resolved_declared_member_count")) is not int
        or row["resolved_declared_member_count"] != len(resolved)
    ):
        raise CensusError(f"campaign workspace member count is invalid: {path}")
    declared = row.get("declared_member_pattern_count")
    if type(declared) is not int or declared < len(row["declared_member_patterns"]):
        raise CensusError(f"campaign declared workspace count is invalid: {path}")
    if (
        type(row.get("root_package_present")) is not bool
        or row.get("effective_cargo_membership_state") != "NOT_EVALUATED"
    ):
        raise CensusError(f"campaign workspace evidence state is invalid: {path}")


def _validate_workspace_row(
    row: Mapping[str, Any], by_path: Mapping[str, Mapping[str, Any]]
) -> None:
    path = row["manifest_path"]
    if path not in by_path or PurePosixPath(path).name != "Cargo.toml":
        raise CensusError(f"campaign workspace manifest is missing: {path}")
    _validate_workspace_patterns(row, path)
    _validate_workspace_members(row, path, by_path)


def _validate_workspaces(manifest: Manifest) -> None:
    workspaces = manifest.header.get("cargo_workspaces")
    if type(workspaces) is not list or any(
        type(row) is not dict for row in workspaces
    ):
        raise CensusError("campaign workspace inventory is invalid")
    paths = [row.get("manifest_path") for row in workspaces]
    if any(type(path) is not str for path in paths) or paths != _ordered(set(paths)):
        raise CensusError(
            "campaign workspace paths must be unique and UTF-8 byte sorted"
        )
    by_path = {record["path"]: record for record in manifest.files}
    for row in workspaces:
        _validate_workspace_row(row, by_path)
    expected_counts = {
        row["manifest_path"]: row["resolved_declared_member_count"]
        for row in workspaces
    }
    if manifest.header.get("workspace_member_counts") != expected_counts:
        raise CensusError("campaign workspace summary counts disagree")


def _validate_campaign_records(
    files: Sequence[Mapping[str, Any]],
    scopes: Sequence[tuple[str, str]],
    provider_prefixes: Sequence[str],
) -> None:
    for record in files:
        path = record["path"]
        expected_fields = {
            "schema": SCHEMA,
            "owner": _owner(path, scopes),
            "evidence_state": _EVIDENCE_STATE,
            "behavioral_review_state": _REVIEW_STATE,
            "migration_disposition": _migration_disposition(path),
            "finding_ids": _file_findings(path, provider_prefixes),
        }
        for field, expected in expected_fields.items():
            if record.get(field) != expected:
                raise CensusError(f"campaign {field} is invalid for {path}")


def validate_manifest(manifest: Manifest) -> None:
    """Validate inventory structure while preserving every pending obligation."""

    header = manifest.header
    required = {
        "schema": SCHEMA,
        "generator_version": GENERATOR_VERSION,
        "dependency_generator_version": _surface.GENERATOR_VERSION,
        "manifest_semantics": MANIFEST_SEMANTICS,
        "evidence_state": _EVIDENCE_STATE,
        "behavioral_review_state": _REVIEW_STATE,
        "coverage_state": _COVERAGE_STATE,
        "owner_semantics": _OWNER_SEMANTICS,
    }
    for key, expected in required.items():
        if header.get(key) != expected:
            raise CensusError(f"campaign {key} is missing or invalid")
    paths = [record.get("path") for record in manifest.files]
    if any(type(path) is not str or not path for path in paths):
        raise CensusError("campaign file record has no path")
    scopes = _scopes(paths)
    provider_prefixes = _provider_prefixes(paths)
    source_header = dict(header)
    source_header.update(
        schema=_surface.SCHEMA,
        generator_version=_surface.GENERATOR_VERSION,
        manifest_semantics=_surface.MANIFEST_SEMANTICS,
    )
    source_files = tuple(
        dict(record, schema=_surface.SCHEMA) for record in manifest.files
    )
    _surface.validate_manifest(
        Manifest(source_header, source_files),
        primary_scopes=scopes,
        extra_seed_paths=_extra_seeds(paths),
    )
    if header.get("provider_prefixes") != list(provider_prefixes):
        raise CensusError("campaign provider prefixes disagree with file records")
    expected_states = {
        name: "PRESENT" if count else "ABSENT_AT_BASELINE"
        for name, count in header["scope_counts"].items()
    }
    if header.get("scope_states") != expected_states:
        raise CensusError("campaign scope states disagree with file records")
    _validate_campaign_records(manifest.files, scopes, provider_prefixes)
    _validate_workspaces(manifest)
    workspaces = header["cargo_workspaces"]
    if header.get("campaign_counts") != _campaign_counts(
        manifest.files, provider_prefixes, workspaces
    ):
        raise CensusError("campaign counts disagree with file records")
    expected_findings = _findings(manifest.files, header["scope_counts"], workspaces)
    if header.get("findings") != expected_findings:
        raise CensusError("campaign findings must preserve open review obligations")


def render_manifest(manifest: Manifest) -> bytes:
    validate_manifest(manifest)
    return b"".join(
        _surface._canonical_line(record)
        for record in (manifest.header, *manifest.files)
    )


def _unique_json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    value: dict[str, Any] = {}
    for key, child in pairs:
        if key in value:
            raise CensusError(f"campaign JSON object contains duplicate key: {key}")
        value[key] = child
    return value


def _load_bytes(data: bytes) -> Manifest:
    if data.startswith(b"\xef\xbb\xbf"):
        raise CensusError("campaign census must be UTF-8 without BOM")
    records: list[dict[str, Any]] = []
    for number, line in enumerate(data.splitlines(), start=1):
        try:
            record = json.loads(
                line.decode("utf-8"), object_pairs_hook=_unique_json_object
            )
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise CensusError(f"campaign census line {number} is invalid JSON") from exc
        if type(record) is not dict:
            raise CensusError(f"campaign census line {number} is not an object")
        records.append(record)
    if not records:
        raise CensusError("campaign census is empty")
    manifest = Manifest(records[0], tuple(records[1:]))
    try:
        validate_manifest(manifest)
    except (TypeError, KeyError, ValueError) as exc:
        raise CensusError("campaign census metadata has invalid types") from exc
    return manifest


def load_manifest(path: Path) -> Manifest:
    if not path.is_file():
        raise CensusError(f"shipped campaign census is missing: {path}")
    return _load_bytes(path.read_bytes())


def write_manifest(root: Path, revision: str, path: Path) -> Manifest:
    manifest = build_manifest(root, revision)
    destination = path if path.is_absolute() else root / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(render_manifest(manifest))
    return manifest


def check_manifest(root: Path, revision: str, path: Path) -> Manifest:
    """Compare shipped bytes against an independently supplied expected baseline."""

    expected_commit = _surface.resolve_commit(root, revision)
    destination = path if path.is_absolute() else root / path
    if not destination.is_file():
        raise CensusError(f"shipped campaign census is missing: {destination}")
    shipped_bytes = destination.read_bytes()
    shipped = _load_bytes(shipped_bytes)
    if (
        shipped.header["baseline_commit"] != expected_commit
        or shipped.header["baseline_tree"] != _surface._tree_sha(root, expected_commit)
    ):
        raise CensusError(
            "campaign census has a stale baseline; expected " + expected_commit
        )
    rebuilt = build_manifest(root, expected_commit)
    if shipped_bytes != render_manifest(rebuilt):
        raise CensusError("shipped campaign census is stale or non-canonical")
    return rebuilt


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("generate", "check"))
    parser.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[3]
    )
    parser.add_argument(
        "--baseline", required=True,
        help="Expected commit, required for both actions",
    )
    parser.add_argument(
        "--output", required=True, type=Path, help="JSONL path to write or check"
    )
    args = parser.parse_args(argv)
    try:
        operation = write_manifest if args.action == "generate" else check_manifest
        manifest = operation(args.root.resolve(), args.baseline, args.output)
    except (CensusError, OSError) as exc:
        print(
            json.dumps({
                "integrity": "REFUSED", "error": str(exc),
                "authority_effect": AUTHORITY_EFFECT,
            }),
            file=sys.stderr,
        )
        return 2
    print(json.dumps({
        "integrity": "PASS",
        "baseline_commit": manifest.header["baseline_commit"],
        "baseline_tree": manifest.header["baseline_tree"],
        "counts": manifest.header["counts"],
        "campaign_counts": manifest.header["campaign_counts"],
        "workspace_member_counts": manifest.header["workspace_member_counts"],
        "coverage": _COVERAGE_STATE,
        "behavioral_review": _REVIEW_STATE,
        "migration_decisions": "OPEN",
        "open_findings": len(manifest.header["findings"]),
        "authority_effect": AUTHORITY_EFFECT,
        "nonclaim": MANIFEST_SEMANTICS,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
