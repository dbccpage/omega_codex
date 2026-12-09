# -*- coding: utf-8 -*-
"""Manifest validation and construction for the attack-surface census."""

from __future__ import annotations

import hashlib
from collections import Counter, defaultdict
from pathlib import Path, PurePosixPath
from typing import Any, Iterable, Mapping, Sequence

from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface import (
    _HEX40,
    _HEX64,
    _ROLE_ATTACK_LANES,
    AUTHORITY_EFFECT,
    GENERATOR_VERSION,
    LEGACY_MARKERS,
    MANIFEST_SEMANTICS,
    PRIMARY_SCOPES,
    REFERENCE_MARKERS,
    SCHEMA,
    CensusError,
    Manifest,
    _BatchBlobReader,
    _disposition,
    _git_text,
    _legacy_classification,
    _role,
    _tree_entries,
    _tree_sha,
    resolve_commit,
)
from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface_graphs import (
    _cargo_dependency_graph,
    _closure,
    _crate_membership_graph,
    _is_under,
    _marker_paths,
    _merge_graphs,
    _path_binding_graph,
    _primary_reasons,
    _python_dependency_graph,
    _rust_dependency_graph,
)

_EDGE_KINDS = {
    "python_import",
    "rust_path_dependency",
    "rust_crate_member",
    "cargo_workspace_member",
    "rust_include",
    "rust_module",
    "workflow_path",
    "generator_path",
    "contract_binding",
    "repository_path_binding",
    "text_reference",
}


def _validate_header_identity(
    header: Mapping[str, Any], primary_scopes: Sequence[tuple[str, str]]
) -> None:
    if header.get("record_type") != "header" or header.get("schema") != SCHEMA:
        raise CensusError("manifest header has the wrong record type or schema")
    if header.get("authority_effect") != AUTHORITY_EFFECT:
        raise CensusError("manifest authority_effect must be None")
    if header.get("generator_version") != GENERATOR_VERSION:
        raise CensusError("manifest generator version is unsupported")
    if header.get("manifest_semantics") != MANIFEST_SEMANTICS:
        raise CensusError("manifest semantics or nonclaim is missing")
    if header.get("reference_markers") != list(REFERENCE_MARKERS):
        raise CensusError("manifest reference-marker rules have drifted")
    expected_scope_rules = [
        {"name": scope, "prefix": prefix} for scope, prefix in primary_scopes
    ]
    if header.get("scope_rules") != expected_scope_rules:
        raise CensusError("manifest primary-scope rules have drifted")
    baseline = header.get("baseline_commit")
    tree = header.get("baseline_tree")
    if type(baseline) is not str or _HEX40.fullmatch(baseline) is None:
        raise CensusError("manifest baseline_commit is not an exact SHA")
    if type(tree) is not str or _HEX40.fullmatch(tree) is None:
        raise CensusError("manifest baseline_tree is not an exact SHA")
    if type(header.get("baseline_commit_timestamp")) is not str:
        raise CensusError("manifest baseline commit timestamp is missing")


def _manifest_paths(
    files: tuple[Mapping[str, Any], ...] | Sequence[Mapping[str, Any]],
    extra_seeds: frozenset[str],
) -> tuple[list[str], set[str]]:
    if not files:
        raise CensusError("manifest refuses an empty attack surface")
    paths = [record.get("path") for record in files]
    if any(type(path) is not str or not path for path in paths):
        raise CensusError("manifest file record has no path")
    expected_order = sorted(paths, key=lambda value: value.encode("utf-8"))
    if paths != expected_order or len(paths) != len(set(paths)):
        raise CensusError("manifest paths must be unique and UTF-8 byte sorted")
    included_paths = set(paths)
    if not extra_seeds.issubset(included_paths):
        raise CensusError("manifest extra seed is missing from file records")
    return paths, included_paths


def _allowed_reasons(
    primary_scopes: Sequence[tuple[str, str]], extra_seeds: frozenset[str]
) -> set[str]:
    allowed = {
        "python-import-closure",
        "rust-crate-dependency-closure",
        "rust-source-dependency-closure",
        "workflow-binding-closure",
        "generator-binding-closure",
        "contract-binding-closure",
        "path-binding-closure",
        "text-reference",
        "legacy-path-reference",
        *(f"primary:{scope}" for scope, _ in primary_scopes),
    }
    if extra_seeds:
        allowed.add("extra-seed")
    return allowed


def _text_reference_marker(target: str, path: str) -> str:
    if not target.startswith("symbol:"):
        raise CensusError(f"manifest text reference is invalid for {path}")
    marker = target.removeprefix("symbol:")
    if marker not in REFERENCE_MARKERS:
        raise CensusError(f"manifest reference marker is invalid for {path}")
    return marker


def _validate_edge(
    edge: object,
    path: str,
    included_paths: set[str],
    marker_targets: set[str],
    edge_keys: list[tuple[str, str]],
) -> None:
    if type(edge) is not dict or set(edge) != {"kind", "target"}:
        raise CensusError(f"manifest dependency edge is invalid for {path}")
    kind = edge.get("kind")
    target = edge.get("target")
    if kind not in _EDGE_KINDS:
        raise CensusError(f"manifest dependency edge kind is invalid for {path}")
    if type(target) is not str or not target:
        raise CensusError(f"manifest dependency target is invalid for {path}")
    if kind == "text_reference":
        marker_targets.add(_text_reference_marker(target, path))
    elif target not in included_paths:
        raise CensusError(f"manifest dependency target is missing: {target}")
    edge_keys.append((kind, target))


def _validate_edges(
    record: Mapping[str, Any], path: str, included_paths: set[str]
) -> set[str]:
    edges = record.get("dependency_edges")
    if type(edges) is not list:
        raise CensusError(f"manifest dependency edges are invalid for {path}")
    marker_targets: set[str] = set()
    edge_keys: list[tuple[str, str]] = []
    for edge in edges:
        _validate_edge(edge, path, included_paths, marker_targets, edge_keys)
    if edge_keys != sorted(set(edge_keys)):
        raise CensusError(f"manifest dependency edges are not canonical for {path}")
    return marker_targets


def _validate_file_shape(record: Mapping[str, Any]) -> str:
    if record.get("record_type") != "file" or record.get("schema") != SCHEMA:
        raise CensusError("manifest contains a non-file record")
    path = record["path"]
    if record.get("mode") not in {"100644", "100755", "120000"}:
        raise CensusError(f"manifest mode is invalid for {path}")
    pure = PurePosixPath(path)
    if (
        "\\" in path
        or pure.is_absolute()
        or any(part in {"", ".", ".."} for part in pure.parts)
    ):
        raise CensusError(f"manifest path is not normalized: {path}")
    if type(record.get("blob_oid")) is not str or _HEX40.fullmatch(record["blob_oid"]) is None:
        raise CensusError(f"manifest blob OID is invalid for {path}")
    if type(record.get("sha256")) is not str or _HEX64.fullmatch(record["sha256"]) is None:
        raise CensusError(f"manifest SHA-256 is invalid for {path}")
    if type(record.get("byte_count")) is not int or record["byte_count"] < 0:
        raise CensusError(f"manifest byte count is invalid for {path}")
    return path


def _validate_role_and_reasons(
    record: Mapping[str, Any],
    path: str,
    primary_scopes: Sequence[tuple[str, str]],
    extra_seeds: frozenset[str],
    allowed_reasons: set[str],
) -> tuple[str, list[str]]:
    role = record.get("role")
    reasons = record.get("inclusion_reasons")
    if role != _role(path) or role not in _ROLE_ATTACK_LANES:
        raise CensusError(f"manifest role is invalid for {path}")
    if type(reasons) is not list or not reasons:
        raise CensusError(f"manifest classification is incomplete for {path}")
    if (
        reasons != sorted(set(reasons))
        or any(
            type(reason) is not str or reason not in allowed_reasons
            for reason in reasons
        )
        or not _primary_reasons(path, primary_scopes).issubset(reasons)
        or ("extra-seed" in reasons) != (path in extra_seeds)
    ):
        raise CensusError(f"manifest inclusion reasons are invalid for {path}")
    return role, reasons


def _validate_assignment(
    record: Mapping[str, Any],
    path: str,
    role: str,
    reasons: list[str],
    marker_targets: set[str],
) -> tuple[str, bool]:
    has_text_reference = bool(marker_targets)
    has_legacy_reference = bool(marker_targets & LEGACY_MARKERS)
    if ("text-reference" in reasons) != has_text_reference or (
        "legacy-path-reference" in reasons
    ) != has_legacy_reference:
        raise CensusError(f"manifest marker classification is invalid for {path}")
    expected_lanes = set(_ROLE_ATTACK_LANES[role])
    if has_legacy_reference:
        expected_lanes.add("legacy-path-classification")
    lanes = record.get("attack_lanes")
    if lanes != sorted(expected_lanes):
        raise CensusError(f"manifest attack assignment is incomplete for {path}")
    expected_disposition = _disposition(path, role, marker_targets)
    if record.get("disposition") != expected_disposition:
        raise CensusError(f"manifest disposition is invalid for {path}")
    expected_legacy_class = (
        _legacy_classification(path, role) if has_legacy_reference else None
    )
    if record.get("legacy_reference_class") != expected_legacy_class:
        raise CensusError(f"manifest legacy classification is invalid for {path}")
    return expected_disposition, has_legacy_reference


def _validate_file_record(
    record: Mapping[str, Any],
    *,
    primary_scopes: Sequence[tuple[str, str]],
    extra_seeds: frozenset[str],
    allowed_reasons: set[str],
    included_paths: set[str],
) -> tuple[str, str, list[str], bool]:
    path = _validate_file_shape(record)
    role, reasons = _validate_role_and_reasons(
        record, path, primary_scopes, extra_seeds, allowed_reasons
    )
    marker_targets = _validate_edges(record, path, included_paths)
    disposition, has_legacy = _validate_assignment(
        record, path, role, reasons, marker_targets
    )
    return role, disposition, reasons, has_legacy


def _validate_file_records(
    files: Sequence[Mapping[str, Any]],
    *,
    primary_scopes: Sequence[tuple[str, str]],
    extra_seeds: frozenset[str],
    included_paths: set[str],
) -> tuple[Counter[str], Counter[str], Counter[str], int]:
    roles: Counter[str] = Counter()
    dispositions: Counter[str] = Counter()
    reasons_seen: Counter[str] = Counter()
    legacy_reference_count = 0
    allowed_reasons = _allowed_reasons(primary_scopes, extra_seeds)
    for record in files:
        role, disposition, reasons, has_legacy = _validate_file_record(
            record,
            primary_scopes=primary_scopes,
            extra_seeds=extra_seeds,
            allowed_reasons=allowed_reasons,
            included_paths=included_paths,
        )
        roles[role] += 1
        dispositions[disposition] += 1
        reasons_seen.update(reasons)
        legacy_reference_count += int(has_legacy)
    return roles, dispositions, reasons_seen, legacy_reference_count


def _validate_header_counts(
    header: Mapping[str, Any],
    *,
    files: Sequence[Mapping[str, Any]],
    paths: list[str],
    primary_scopes: Sequence[tuple[str, str]],
    roles: Counter[str],
    dispositions: Counter[str],
    reasons_seen: Counter[str],
    legacy_reference_count: int,
) -> None:
    counts = header.get("counts")
    if (
        type(counts) is not dict
        or counts.get("included_files") != len(files)
        or type(counts.get("tracked_files")) is not int
        or counts["tracked_files"] < len(files)
        or counts.get("excluded_files") != counts["tracked_files"] - len(files)
        or counts.get("legacy_reference_files") != legacy_reference_count
    ):
        raise CensusError("manifest header count disagrees with file records")
    scope_counts = {
        scope: sum(1 for path in paths if _is_under(path, prefix))
        for scope, prefix in primary_scopes
    }
    expected_legacy_state = (
        "PRESENT"
        if scope_counts.get("legacy_symbol_game", 0)
        else "ABSENT_AT_BASELINE"
    )
    if header.get("scope_counts") != scope_counts:
        raise CensusError("manifest scope counts disagree with file records")
    if header.get("legacy_root_state") != expected_legacy_state:
        raise CensusError("manifest legacy-root state disagrees with file records")
    if header.get("role_counts") != dict(sorted(roles.items())):
        raise CensusError("manifest role counts disagree with file records")
    if header.get("disposition_counts") != dict(sorted(dispositions.items())):
        raise CensusError("manifest disposition counts disagree with file records")
    if header.get("selection_reason_counts") != dict(sorted(reasons_seen.items())):
        raise CensusError("manifest reason counts disagree with file records")


def validate_manifest(
    manifest: Manifest,
    *,
    primary_scopes: Sequence[tuple[str, str]] = PRIMARY_SCOPES,
    extra_seed_paths: Iterable[str] = (),
) -> None:
    """Validate the default census or an explicitly supplied wider selection."""

    extra_seeds = frozenset(extra_seed_paths)
    header = manifest.header
    files = manifest.files
    _validate_header_identity(header, primary_scopes)
    paths, included_paths = _manifest_paths(files, extra_seeds)
    roles, dispositions, reasons_seen, legacy_reference_count = _validate_file_records(
        files,
        primary_scopes=primary_scopes,
        extra_seeds=extra_seeds,
        included_paths=included_paths,
    )
    _validate_header_counts(
        header,
        files=files,
        paths=paths,
        primary_scopes=primary_scopes,
        roles=roles,
        dispositions=dispositions,
        reasons_seen=reasons_seen,
        legacy_reference_count=legacy_reference_count,
    )


def _reject_non_blobs(entries) -> None:
    if any(entry.object_type != "blob" for entry in entries.values()):
        unsupported = sorted(
            entry.path for entry in entries.values() if entry.object_type != "blob"
        )
        raise CensusError(
            "attack surface contains unsupported non-blob Git objects: "
            + ", ".join(unsupported[:5])
        )


def _primary_selection_reasons(entries, extra_seeds, primary_scopes):
    reasons: dict[str, set[str]] = defaultdict(set)
    for path in entries:
        reasons[path].update(_primary_reasons(path, primary_scopes))
        if path in extra_seeds:
            reasons[path].add("extra-seed")
    return reasons


def _add_marker_reasons(reasons, markers_by_path) -> None:
    for path, markers in markers_by_path.items():
        reasons[path].add("text-reference")
        if markers & LEGACY_MARKERS:
            reasons[path].add("legacy-path-reference")


def _add_included_python_edges(python_directed, included_paths, dependency_edges, incident_kinds) -> None:
    for source, targets in python_directed.items():
        for target in targets:
            if source in included_paths and target in included_paths:
                dependency_edges[source].add(("python_import", target))
                incident_kinds[source].add("python_import")
                incident_kinds[target].add("python_import")


def _add_included_kind_edges(
    directed, edge_kinds, included_paths, dependency_edges, incident_kinds
) -> None:
    for source, targets in directed.items():
        for target in targets:
            if source not in included_paths or target not in included_paths:
                continue
            kind = edge_kinds[(source, target)]
            dependency_edges[source].add((kind, target))
            incident_kinds[source].add(kind)
            incident_kinds[target].add(kind)


def _accumulate_dependency_edges(
    included_paths,
    python_directed,
    cargo_directed,
    cargo_edge_kinds,
    rust_directed,
    rust_edge_kinds,
    path_directed,
    path_edge_kinds,
    crate_directed,
    crate_edge_kinds,
):
    dependency_edges: dict[str, set[tuple[str, str]]] = defaultdict(set)
    incident_kinds: dict[str, set[str]] = defaultdict(set)
    _add_included_python_edges(
        python_directed, included_paths, dependency_edges, incident_kinds
    )
    for directed, edge_kinds in (
        (cargo_directed, cargo_edge_kinds),
        (rust_directed, rust_edge_kinds),
        (path_directed, path_edge_kinds),
        (crate_directed, crate_edge_kinds),
    ):
        _add_included_kind_edges(
            directed, edge_kinds, included_paths, dependency_edges, incident_kinds
        )
    return dependency_edges, incident_kinds


def _apply_incident_reasons(reasons, included_paths, incident_kinds) -> None:
    reason_by_kind = {
        "python_import": "python-import-closure",
        "rust_path_dependency": "rust-crate-dependency-closure",
        "cargo_workspace_member": "rust-crate-dependency-closure",
        "rust_crate_member": "rust-crate-dependency-closure",
        "rust_include": "rust-source-dependency-closure",
        "rust_module": "rust-source-dependency-closure",
        "workflow_path": "workflow-binding-closure",
        "generator_path": "generator-binding-closure",
        "contract_binding": "contract-binding-closure",
        "repository_path_binding": "path-binding-closure",
    }
    for path in included_paths:
        reasons[path].update(reason_by_kind[kind] for kind in incident_kinds[path])


def _digest_included(repo_root: Path, entries, included_paths):
    digest_by_oid: dict[str, tuple[str, int]] = {}
    with _BatchBlobReader(repo_root) as reader:
        for oid in sorted({entries[path].oid for path in included_paths}):
            data = reader.read(oid)
            digest_by_oid[oid] = (hashlib.sha256(data).hexdigest(), len(data))
    return digest_by_oid


def _file_record(path, entries, digest_by_oid, markers_by_path, dependency_edges, reasons):
    entry = entries[path]
    sha256, observed_size = digest_by_oid[entry.oid]
    if entry.byte_count != observed_size:
        raise CensusError(
            f"Git tree size disagrees with blob bytes for {path}: "
            f"{entry.byte_count} != {observed_size}"
        )
    role = _role(path)
    markers = markers_by_path.get(path, set())
    lanes = set(_ROLE_ATTACK_LANES[role])
    if markers & LEGACY_MARKERS:
        lanes.add("legacy-path-classification")

    edges = set(dependency_edges.get(path, ()))
    for marker in markers:
        edges.add(("text_reference", f"symbol:{marker}"))

    legacy_class = (
        _legacy_classification(path, role) if markers & LEGACY_MARKERS else None
    )
    record: dict[str, Any] = {
        "attack_lanes": sorted(lanes),
        "blob_oid": entry.oid,
        "byte_count": observed_size,
        "dependency_edges": [
            {"kind": kind, "target": target}
            for kind, target in sorted(edges)
        ],
        "disposition": _disposition(path, role, markers),
        "inclusion_reasons": sorted(reasons[path]),
        "mode": entry.mode,
        "path": path,
        "record_type": "file",
        "role": role,
        "schema": SCHEMA,
        "sha256": sha256,
    }
    if legacy_class is not None:
        record["legacy_reference_class"] = legacy_class
    return record


def build_manifest(
    root: Path,
    revision: str,
    *,
    primary_scopes: Sequence[tuple[str, str]] = PRIMARY_SCOPES,
    extra_seed_paths: Iterable[str] = (),
) -> Manifest:
    """Build an exact inventory; omitted selection inputs preserve v1 output.

    A caller supplying wider scopes or seeds must pass the same selection to
    ``validate_manifest``. The existing CLI and shipped-manifest checker retain
    their original, fixed selection.
    """

    repo_root = root.resolve()
    commit = resolve_commit(repo_root, revision)
    tree_sha = _tree_sha(repo_root, commit)
    entries = _tree_entries(repo_root, commit)
    extra_seeds = frozenset(extra_seed_paths)
    if not extra_seeds.issubset(entries):
        missing = sorted(extra_seeds.difference(entries))
        raise CensusError(f"extra seed paths are missing from baseline: {missing!r}")
    _reject_non_blobs(entries)
    reasons = _primary_selection_reasons(entries, extra_seeds, primary_scopes)
    markers_by_path = _marker_paths(repo_root, commit, entries)
    _add_marker_reasons(reasons, markers_by_path)

    python_directed, python_undirected = _python_dependency_graph(repo_root, entries)
    cargo_directed, cargo_undirected, package_names, cargo_edge_kinds = (
        _cargo_dependency_graph(repo_root, entries)
    )
    rust_directed, rust_undirected, rust_edge_kinds = _rust_dependency_graph(
        repo_root, entries
    )
    path_directed, path_undirected, path_edge_kinds = _path_binding_graph(
        repo_root, entries
    )
    crate_directed, crate_undirected, crate_edge_kinds = _crate_membership_graph(
        entries, package_names
    )

    combined_undirected = _merge_graphs(
        python_undirected,
        cargo_undirected,
        rust_undirected,
        path_undirected,
        crate_undirected,
    )
    seed_paths = {
        path
        for path in entries
        if _primary_reasons(path, primary_scopes)
        or path in markers_by_path
        or path in extra_seeds
    }
    included_paths = _closure(seed_paths, combined_undirected)
    if not included_paths:
        raise CensusError("attack surface inventory found zero files")

    dependency_edges, incident_kinds = _accumulate_dependency_edges(
        included_paths,
        python_directed,
        cargo_directed,
        cargo_edge_kinds,
        rust_directed,
        rust_edge_kinds,
        path_directed,
        path_edge_kinds,
        crate_directed,
        crate_edge_kinds,
    )
    _apply_incident_reasons(reasons, included_paths, incident_kinds)
    digest_by_oid = _digest_included(repo_root, entries, included_paths)
    file_records: list[Mapping[str, Any]] = [
        _file_record(
            path, entries, digest_by_oid, markers_by_path, dependency_edges, reasons
        )
        for path in sorted(included_paths, key=lambda value: value.encode("utf-8"))
    ]

    role_counts = Counter(str(record["role"]) for record in file_records)
    disposition_counts = Counter(
        str(record["disposition"]) for record in file_records
    )
    reason_counts = Counter(
        reason for record in file_records for reason in record["inclusion_reasons"]
    )
    scope_counts = {
        scope: sum(1 for path in entries if _is_under(path, prefix))
        for scope, prefix in primary_scopes
    }
    legacy_reference_count = sum(
        1 for markers in markers_by_path.values() if markers & LEGACY_MARKERS
    )
    commit_timestamp = _git_text(repo_root, ["show", "-s", "--format=%cI", commit])
    header: dict[str, Any] = {
        "authority_effect": AUTHORITY_EFFECT,
        "baseline_commit": commit,
        "baseline_commit_timestamp": commit_timestamp,
        "baseline_tree": tree_sha,
        "counts": {
            "excluded_files": len(entries) - len(file_records),
            "included_files": len(file_records),
            "legacy_reference_files": legacy_reference_count,
            "tracked_files": len(entries),
        },
        "disposition_counts": dict(sorted(disposition_counts.items())),
        "generator_version": GENERATOR_VERSION,
        "legacy_root_state": (
            "PRESENT"
            if scope_counts.get("legacy_symbol_game", 0)
            else "ABSENT_AT_BASELINE"
        ),
        "manifest_semantics": MANIFEST_SEMANTICS,
        "record_type": "header",
        "reference_markers": list(REFERENCE_MARKERS),
        "role_counts": dict(sorted(role_counts.items())),
        "scope_counts": scope_counts,
        "scope_rules": [
            {"name": scope, "prefix": prefix} for scope, prefix in primary_scopes
        ],
        "schema": SCHEMA,
        "selection_reason_counts": dict(sorted(reason_counts.items())),
    }
    manifest = Manifest(header=header, files=tuple(file_records))
    validate_manifest(
        manifest, primary_scopes=primary_scopes, extra_seed_paths=extra_seeds
    )
    return manifest


