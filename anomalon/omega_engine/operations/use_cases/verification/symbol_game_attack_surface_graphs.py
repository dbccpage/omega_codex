# -*- coding: utf-8 -*-
"""Dependency graphs for the Symbol Game attack-surface census."""

from __future__ import annotations

import ast
import io
import re
import tokenize
from collections import defaultdict, deque
from pathlib import Path, PurePosixPath
from typing import Any, Iterable, Iterator, Mapping, Sequence

import tomllib

from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface import (
    _PY_IDENTIFIER,
    _REPOSITORY_PATH,
    _RUST_INCLUDE,
    _RUST_MODULE,
    _RUST_PATH_MODULE,
    PRIMARY_SCOPES,
    REFERENCE_MARKERS,
    CensusError,
    ImportSpec,
    TreeEntry,
    _BatchBlobReader,
    _git,
)


def _is_under(path: str, root: str) -> bool:
    return path == root or path.startswith(root + "/")


def _primary_reasons(
    path: str, primary_scopes: Sequence[tuple[str, str]] = PRIMARY_SCOPES
) -> set[str]:
    return {
        f"primary:{scope}"
        for scope, prefix in primary_scopes
        if _is_under(path, prefix)
    }


def _marker_paths(
    root: Path, commit: str, entries: Mapping[str, TreeEntry]
) -> dict[str, set[str]]:
    """Map text paths to exact Symbol Game markers found by Git."""

    found: dict[str, set[str]] = defaultdict(set)
    prefix = (commit + ":").encode("ascii")
    for marker in REFERENCE_MARKERS:
        raw = _git(
            root,
            [
                "grep",
                "-I",
                "-l",
                "-z",
                "--fixed-strings",
                "-e",
                marker,
                commit,
                "--",
                ".",
            ],
            allowed_codes=frozenset({0, 1}),
        )
        for token in raw.split(b"\0"):
            if not token:
                continue
            if not token.startswith(prefix):
                raise CensusError("git grep result is not bound to the baseline commit")
            path = token[len(prefix) :].decode("utf-8", errors="strict")
            if path not in entries:
                raise CensusError(f"git grep named a path outside the tree: {path}")
            found[path].add(marker)
    return found


def _module_aliases(path: str) -> tuple[str, ...]:
    if not path.endswith(".py"):
        return ()
    parts = path[:-3].split("/")
    if parts[-1] == "__init__":
        parts = parts[:-1]
    if not parts or any(_PY_IDENTIFIER.fullmatch(part) is None for part in parts):
        return ()
    aliases = [".".join(parts)]
    if "src" in parts:
        index = parts.index("src")
        if index + 1 < len(parts):
            aliases.append(".".join(parts[index + 1 :]))
    return tuple(dict.fromkeys(alias for alias in aliases if alias))


def _decode_python(data: bytes, path: str) -> str:
    try:
        encoding, _ = tokenize.detect_encoding(io.BytesIO(data).readline)
        return data.decode(encoding, errors="strict")
    except (LookupError, SyntaxError, UnicodeDecodeError) as exc:
        raise CensusError(f"Python source encoding refused for {path}: {exc}") from exc


def _imports_from_ast(source: str, path: str) -> tuple[ImportSpec, ...]:
    try:
        tree = ast.parse(source, filename=path)
    except SyntaxError as exc:
        message = (
            "Python source cannot be parsed for dependency closure: "
            f"{path}:{exc.lineno}"
        )
        raise CensusError(message) from exc
    imports: list[ImportSpec] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports.extend(ImportSpec(alias.name) for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            imports.append(
                ImportSpec(
                    node.module or "",
                    level=node.level,
                    names=tuple(
                        alias.name for alias in node.names if alias.name != "*"
                    ),
                )
            )
        elif isinstance(node, ast.Call) and node.args:
            function_name = ""
            if isinstance(node.func, ast.Name):
                function_name = node.func.id
            elif isinstance(node.func, ast.Attribute) and isinstance(
                node.func.value, ast.Name
            ):
                function_name = f"{node.func.value.id}.{node.func.attr}"
            first = node.args[0]
            if function_name in {
                "__import__",
                "import_module",
                "importlib.import_module",
            } and isinstance(first, ast.Constant) and isinstance(first.value, str):
                imports.append(ImportSpec(first.value))
    return tuple(imports)


def _resolve_import_module(
    source_path: str,
    source_module: str,
    spec: ImportSpec,
) -> tuple[str, ...]:
    module = spec.module
    if spec.level:
        package = source_module.split(".")
        if not source_path.endswith("/__init__.py"):
            package = package[:-1]
        keep = len(package) - spec.level + 1
        if keep < 0:
            return ()
        prefix = package[:keep]
        if module:
            prefix.extend(module.split("."))
        module = ".".join(prefix)
    candidates: list[str] = []
    if module:
        candidates.append(module)
    for name in spec.names:
        candidates.append(f"{module}.{name}" if module else name)
    return tuple(dict.fromkeys(candidates))


def _python_dependency_graph(
    root: Path,
    entries: Mapping[str, TreeEntry],
) -> tuple[dict[str, set[str]], dict[str, set[str]]]:
    """Return directed imports and an undirected closure graph."""

    python_entries = [entry for entry in entries.values() if entry.path.endswith(".py")]
    modules: dict[str, set[str]] = defaultdict(set)
    path_module: dict[str, str] = {}
    for entry in python_entries:
        aliases = _module_aliases(entry.path)
        if aliases:
            path_module[entry.path] = aliases[0]
            for alias in aliases:
                modules[alias].add(entry.path)

    directed: dict[str, set[str]] = defaultdict(set)
    undirected: dict[str, set[str]] = defaultdict(set)
    with _BatchBlobReader(root) as reader:
        for entry in sorted(python_entries, key=lambda item: item.path.encode("utf-8")):
            source_module = path_module.get(entry.path)
            if source_module is None:
                continue
            source = _decode_python(reader.read(entry.oid), entry.path)
            for spec in _imports_from_ast(source, entry.path):
                for candidate in _resolve_import_module(
                    entry.path, source_module, spec
                ):
                    for target in sorted(modules.get(candidate, ())):
                        if target == entry.path:
                            continue
                        directed[entry.path].add(target)
                        undirected[entry.path].add(target)
                        undirected[target].add(entry.path)
    return directed, undirected


def _normalise_repo_path(parent: PurePosixPath, raw: str) -> str:
    parts: list[str] = []
    for part in (parent / PurePosixPath(raw.replace("\\", "/"))).parts:
        if part in {"", "."}:
            continue
        if part == "..":
            if not parts:
                raise CensusError(f"Cargo path dependency escapes repository: {raw}")
            parts.pop()
        else:
            parts.append(part)
    return "/".join(parts)


def _path_glob_matches(path: str, pattern: str) -> bool:
    """Match a repository glob without letting ``*`` cross path separators."""

    translated: list[str] = []
    index = 0
    while index < len(pattern):
        char = pattern[index]
        if char == "*":
            if index + 1 < len(pattern) and pattern[index + 1] == "*":
                while index + 1 < len(pattern) and pattern[index + 1] == "*":
                    index += 1
                translated.append(".*")
            else:
                translated.append("[^/]*")
        elif char == "?":
            translated.append("[^/]")
        else:
            translated.append(re.escape(char))
        index += 1
    return re.fullmatch("".join(translated), path) is not None


def _dependency_tables(value: Mapping[str, Any]) -> Iterator[Mapping[str, Any]]:
    for key, child in value.items():
        if key in {"dependencies", "dev-dependencies", "build-dependencies"}:
            if isinstance(child, dict):
                yield child
        elif isinstance(child, dict):
            yield from _dependency_tables(child)


def _record_directed_edge(
    directed: dict[str, set[str]],
    undirected: dict[str, set[str]],
    edge_kinds: dict[tuple[str, str], str],
    source: str,
    target: str,
    kind: str,
) -> None:
    directed[source].add(target)
    undirected[source].add(target)
    undirected[target].add(source)
    edge_kinds[(source, target)] = kind


def _cargo_path_edges(
    path: str,
    wire: Mapping[str, Any],
    manifests: Mapping[str, TreeEntry],
    directed: dict[str, set[str]],
    undirected: dict[str, set[str]],
    edge_kinds: dict[tuple[str, str], str],
) -> None:
    for table in _dependency_tables(wire):
        for spec in table.values():
            if not isinstance(spec, dict) or not isinstance(spec.get("path"), str):
                continue
            target_dir = _normalise_repo_path(PurePosixPath(path).parent, spec["path"])
            target = f"{target_dir}/Cargo.toml"
            if target not in manifests:
                message = (
                    f"Cargo dependency from {path} names missing manifest {target}"
                )
                raise CensusError(message)
            _record_directed_edge(
                directed, undirected, edge_kinds, path, target, "rust_path_dependency"
            )


def _workspace_member_targets(
    path: str,
    parent: PurePosixPath,
    raw_member: str,
    manifests: Mapping[str, TreeEntry],
    excluded_patterns: list[str],
) -> set[str]:
    if not isinstance(raw_member, str):
        raise CensusError(f"Cargo workspace member is not text: {path}")
    member_pattern = _normalise_repo_path(parent, raw_member).rstrip("/")
    manifest_pattern = f"{member_pattern}/Cargo.toml"
    targets = {
        candidate
        for candidate in manifests
        if _path_glob_matches(candidate, manifest_pattern)
        and not any(
            _path_glob_matches(str(PurePosixPath(candidate).parent), excluded_pattern)
            for excluded_pattern in excluded_patterns
        )
    }
    if not targets and not any(char in raw_member for char in "*?[{"):
        raise CensusError(
            f"Cargo workspace member from {path} names missing manifest "
            f"{manifest_pattern}"
        )
    return targets


def _link_workspace_members(
    path: str,
    targets: set[str],
    directed: dict[str, set[str]],
    undirected: dict[str, set[str]],
    edge_kinds: dict[tuple[str, str], str],
) -> None:
    for target in sorted(targets):
        if target == path:
            continue
        _record_directed_edge(
            directed, undirected, edge_kinds, path, target, "cargo_workspace_member"
        )


def _cargo_workspace_edges(
    path: str,
    wire: Mapping[str, Any],
    manifests: Mapping[str, TreeEntry],
    directed: dict[str, set[str]],
    undirected: dict[str, set[str]],
    edge_kinds: dict[tuple[str, str], str],
) -> None:
    workspace = wire.get("workspace")
    if not isinstance(workspace, dict):
        return
    raw_members = workspace.get("members", [])
    if not isinstance(raw_members, list):
        raise CensusError(f"Cargo workspace members are not a list: {path}")
    raw_exclude = workspace.get("exclude", [])
    if not isinstance(raw_exclude, list):
        raise CensusError(f"Cargo workspace exclude is not a list: {path}")
    parent = PurePosixPath(path).parent
    excluded_patterns = [
        _normalise_repo_path(parent, item)
        for item in raw_exclude
        if isinstance(item, str)
    ]
    for raw_member in raw_members:
        targets = _workspace_member_targets(
            path, parent, raw_member, manifests, excluded_patterns
        )
        _link_workspace_members(path, targets, directed, undirected, edge_kinds)


def _cargo_dependency_graph(
    root: Path,
    entries: Mapping[str, TreeEntry],
) -> tuple[
    dict[str, set[str]],
    dict[str, set[str]],
    dict[str, str],
    dict[tuple[str, str], str],
]:
    manifests = {
        path: entry for path, entry in entries.items() if path.endswith("Cargo.toml")
    }
    directed: dict[str, set[str]] = defaultdict(set)
    undirected: dict[str, set[str]] = defaultdict(set)
    package_names: dict[str, str] = {}
    edge_kinds: dict[tuple[str, str], str] = {}
    with _BatchBlobReader(root) as reader:
        for path, entry in sorted(manifests.items()):
            try:
                source = reader.read(entry.oid).decode("utf-8", errors="strict")
                wire = tomllib.loads(source)
            except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
                message = f"Cargo manifest cannot be parsed: {path}: {exc}"
                raise CensusError(message) from exc
            package = wire.get("package")
            if isinstance(package, dict) and isinstance(package.get("name"), str):
                package_names[path] = package["name"]
            _cargo_path_edges(path, wire, manifests, directed, undirected, edge_kinds)
            _cargo_workspace_edges(
                path, wire, manifests, directed, undirected, edge_kinds
            )
    return directed, undirected, package_names, edge_kinds


def _link(
    directed: dict[str, set[str]],
    undirected: dict[str, set[str]],
    source: str,
    target: str,
) -> None:
    if source == target:
        return
    directed[source].add(target)
    undirected[source].add(target)
    undirected[target].add(source)


def _rust_module_directories(path: str) -> tuple[PurePosixPath, ...]:
    pure = PurePosixPath(path)
    parent = pure.parent
    if pure.name in {"lib.rs", "main.rs", "build.rs", "mod.rs"}:
        return (parent,)
    return (parent / pure.stem, parent)


def _resolved_repo_target(source_path: str, raw_target: str) -> str | None:
    try:
        return _normalise_repo_path(PurePosixPath(source_path).parent, raw_target)
    except CensusError:
        return None


def _rust_include_edges(
    entry: TreeEntry,
    source: str,
    entries: Mapping[str, TreeEntry],
    directed: dict[str, set[str]],
    undirected: dict[str, set[str]],
    edge_kinds: dict[tuple[str, str], str],
) -> None:
    for match in _RUST_INCLUDE.finditer(source):
        target = _resolved_repo_target(entry.path, match.group(2))
        if target in entries:
            _link(directed, undirected, entry.path, target)
            edge_kinds[(entry.path, target)] = "rust_include"


def _rust_path_module_edges(
    entry: TreeEntry,
    source: str,
    entries: Mapping[str, TreeEntry],
    directed: dict[str, set[str]],
    undirected: dict[str, set[str]],
    edge_kinds: dict[tuple[str, str], str],
) -> list[tuple[int, int]]:
    spans: list[tuple[int, int]] = []
    for match in _RUST_PATH_MODULE.finditer(source):
        spans.append(match.span())
        target = _resolved_repo_target(entry.path, match.group(1))
        if target in entries:
            _link(directed, undirected, entry.path, target)
            edge_kinds[(entry.path, target)] = "rust_module"
    return spans


def _rust_module_edges(
    entry: TreeEntry,
    source: str,
    entries: Mapping[str, TreeEntry],
    spans: list[tuple[int, int]],
    directed: dict[str, set[str]],
    undirected: dict[str, set[str]],
    edge_kinds: dict[tuple[str, str], str],
) -> None:
    for match in _RUST_MODULE.finditer(source):
        if any(start <= match.start() < end for start, end in spans):
            continue
        module = match.group(1)
        targets: set[str] = set()
        for directory in _rust_module_directories(entry.path):
            targets.update(
                candidate
                for candidate in (
                    str(directory / f"{module}.rs"),
                    str(directory / module / "mod.rs"),
                )
                if candidate in entries
            )
        for target in sorted(targets):
            _link(directed, undirected, entry.path, target)
            edge_kinds[(entry.path, target)] = "rust_module"


def _rust_dependency_graph(
    root: Path, entries: Mapping[str, TreeEntry]
) -> tuple[dict[str, set[str]], dict[str, set[str]], dict[tuple[str, str], str]]:
    """Resolve tracked Rust modules and literal include-family inputs."""

    directed: dict[str, set[str]] = defaultdict(set)
    undirected: dict[str, set[str]] = defaultdict(set)
    edge_kinds: dict[tuple[str, str], str] = {}
    rust_entries = [entry for entry in entries.values() if entry.path.endswith(".rs")]
    with _BatchBlobReader(root) as reader:
        for entry in sorted(rust_entries, key=lambda item: item.path.encode("utf-8")):
            try:
                source = reader.read(entry.oid).decode("utf-8", errors="strict")
            except UnicodeDecodeError as exc:
                raise CensusError(f"Rust source is not UTF-8: {entry.path}") from exc
            _rust_include_edges(
                entry, source, entries, directed, undirected, edge_kinds
            )
            spans = _rust_path_module_edges(
                entry, source, entries, directed, undirected, edge_kinds
            )
            _rust_module_edges(
                entry, source, entries, spans, directed, undirected, edge_kinds
            )
    return directed, undirected, edge_kinds


def _path_targets(
    source_path: str,
    raw: str,
    entries: Mapping[str, TreeEntry],
    top_levels: set[str],
    glob_cache: dict[str, tuple[str, ...]],
) -> tuple[str, ...]:
    candidate = raw.replace("\\", "/").rstrip("/")
    if not candidate or len(candidate) > 512:
        return ()
    first = candidate.split("/", 1)[0]
    try:
        if first in top_levels:
            normalized = _normalise_repo_path(PurePosixPath(), candidate)
        elif candidate.startswith(("./", "../")):
            normalized = _normalise_repo_path(
                PurePosixPath(source_path).parent, candidate
            )
        else:
            return ()
    except CensusError:
        return ()
    if normalized in entries:
        return (normalized,)
    if any(char in normalized for char in "*?[{"):
        if normalized not in glob_cache:
            glob_cache[normalized] = tuple(
                sorted(path for path in entries if _path_glob_matches(path, normalized))
            )
        return glob_cache[normalized]
    return ()


def _path_binding_kind(source: str) -> str:
    lower = source.lower()
    name = PurePosixPath(lower).name
    if source.startswith(".github/workflows/"):
        return "workflow_path"
    if (
        "generat" in name
        or "regen" in name
        or name in {"build.rs", "build.py", "build.ps1", "build.sh"}
    ):
        return "generator_path"
    if any(token in lower for token in ("contract", "packet", "binding")):
        return "contract_binding"
    return "repository_path_binding"


def _path_binding_graph(
    root: Path, entries: Mapping[str, TreeEntry]
) -> tuple[dict[str, set[str]], dict[str, set[str]], dict[tuple[str, str], str]]:
    """Resolve explicit repository paths from exact text blobs.

    This supplies workflow, generator, and contract/path bindings without
    consulting the checkout. Dynamic or constructed paths remain unclaimed.
    """

    directed: dict[str, set[str]] = defaultdict(set)
    undirected: dict[str, set[str]] = defaultdict(set)
    edge_kinds: dict[tuple[str, str], str] = {}
    top_levels = {path.split("/", 1)[0] for path in entries}
    glob_cache: dict[str, tuple[str, ...]] = {}
    with _BatchBlobReader(root) as reader:
        for entry in sorted(entries.values(), key=lambda item: item.path.encode("utf-8")):
            pure = PurePosixPath(entry.path)
            suffix = pure.suffix.lower()
            if not (
                entry.path.startswith(".github/workflows/")
                or suffix
                in {
                    ".py",
                    ".rs",
                    ".js",
                    ".ts",
                    ".ps1",
                    ".sh",
                    ".toml",
                    ".yaml",
                    ".yml",
                    ".json",
                }
            ):
                continue
            data = reader.read(entry.oid)
            if b"\0" in data:
                continue
            try:
                source = data.decode("utf-8", errors="strict")
            except UnicodeDecodeError:
                continue
            for match in _REPOSITORY_PATH.finditer(source):
                targets = _path_targets(
                    entry.path,
                    match.group(1),
                    entries,
                    top_levels,
                    glob_cache,
                )
                kind = _path_binding_kind(entry.path)
                for target in targets:
                    if target == entry.path:
                        continue
                    _link(directed, undirected, entry.path, target)
                    edge_kinds[(entry.path, target)] = kind
    return directed, undirected, edge_kinds


def _crate_membership_graph(
    entries: Mapping[str, TreeEntry], package_names: Mapping[str, str]
) -> tuple[dict[str, set[str]], dict[str, set[str]], dict[tuple[str, str], str]]:
    """Bind each tracked crate file to its nearest package manifest both ways."""

    directed: dict[str, set[str]] = defaultdict(set)
    undirected: dict[str, set[str]] = defaultdict(set)
    edge_kinds: dict[tuple[str, str], str] = {}
    roots = {
        str(PurePosixPath(manifest).parent): manifest for manifest in package_names
    }
    for path in entries:
        matching = [root_path for root_path in roots if _is_under(path, root_path)]
        if not matching:
            continue
        manifest = roots[max(matching, key=len)]
        if path == manifest:
            continue
        _link(directed, undirected, path, manifest)
        _link(directed, undirected, manifest, path)
        edge_kinds[(path, manifest)] = "rust_crate_member"
        edge_kinds[(manifest, path)] = "rust_crate_member"
    return directed, undirected, edge_kinds


def _merge_graphs(*graphs: Mapping[str, set[str]]) -> dict[str, set[str]]:
    merged: dict[str, set[str]] = defaultdict(set)
    for graph in graphs:
        for source, targets in graph.items():
            merged[source].update(targets)
    return merged


def _closure(seeds: Iterable[str], graph: Mapping[str, set[str]]) -> set[str]:
    reached = set(seeds)
    queue = deque(sorted(reached))
    while queue:
        current = queue.popleft()
        for adjacent in sorted(graph.get(current, ())):
            if adjacent not in reached:
                reached.add(adjacent)
                queue.append(adjacent)
    return reached


