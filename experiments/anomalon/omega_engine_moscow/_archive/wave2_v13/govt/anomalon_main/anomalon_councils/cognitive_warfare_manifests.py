"""Agent-manifest frontmatter parsing for the cognitive-warfare gate.

The gate module keeps the public entry point so callers can patch its path
globals. This module only parses the paths it is given.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import json
import os
import re
from pathlib import Path
from typing import Any, Iterable

import yaml

_UID_VALUE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.:-]*$")
_DECLARATION_KEY = re.compile(
    r"^(?P<key>attack_vectors|immune_countermeasures)\s*:\s*(?P<value>.*)$"
)
_BULLET = re.compile(r"^\s*-\s*(?P<value>.*?)\s*$")
_TOP_LEVEL_KEY = re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*\s*:")
_AGENT_HOSTS = (".agents", ".claude", ".codex", ".grok")
_DECLARED_IMMUNITY = re.compile(
    r"^(?:attack_vectors|immune_countermeasures)\s*:", re.MULTILINE
)
_PROSE_IMMUNITY = re.compile(r"^#{1,6} .*immun", re.MULTILINE | re.IGNORECASE)


def _finding(code: str, message: str, **locus: Any) -> dict[str, Any]:
    return {"code": code, **locus, "message": message}


def _finding_identity(finding: dict[str, Any]) -> str:
    identity = {key: finding[key] for key in sorted(finding) if key != "message"}
    return json.dumps(identity, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _sorted_findings(findings: Iterable[dict[str, Any]]) -> list[dict[str, Any]]:
    return sorted(findings, key=_finding_identity)


def _frontmatter_lines(content: str) -> list[str] | None:
    lines = content.splitlines()
    if not lines or lines[0].strip() != "---":
        return None
    for index in range(1, len(lines)):
        if lines[index].strip() == "---":
            return lines[1:index]
    return None


def _parse_quoted_declaration(raw: str) -> str | None:
    try:
        value = ast.literal_eval(raw)
    except (SyntaxError, ValueError):
        return None
    if type(value) is str and _UID_VALUE.fullmatch(value):
        return value
    return None


def _parse_inline_declarations(
    raw: str,
    *,
    manifest: str,
    field: str,
    line: int,
    findings: list[dict[str, Any]],
) -> list[str]:
    try:
        values = ast.literal_eval(raw)
    except (SyntaxError, ValueError):
        try:
            values = yaml.safe_load(raw)
        except yaml.YAMLError:
            findings.append(
                _finding(
                    "MALFORMED_MANIFEST_DECLARATION",
                    f"{manifest} has a malformed inline {field} list.",
                    manifest=manifest,
                    field=field,
                    line=line,
                )
            )
            return []
    if type(values) is not list:
        findings.append(
            _finding(
                "MALFORMED_MANIFEST_DECLARATION",
                f"{manifest} {field} must be a list.",
                manifest=manifest,
                field=field,
                line=line,
            )
        )
        return []
    parsed: list[str] = []
    for value in values:
        if type(value) is not str or not _UID_VALUE.fullmatch(value):
            findings.append(
                _finding(
                    "MALFORMED_MANIFEST_DECLARATION",
                    f"{manifest} contains a non-canonical {field} value.",
                    manifest=manifest,
                    field=field,
                    line=line,
                )
            )
            continue
        parsed.append(value)
    return parsed


def _parse_manifest_frontmatter(
    manifest: str, lines: list[str]
) -> tuple[dict[str, list[str]], list[dict[str, Any]]]:
    declarations = {"attack_vectors": [], "immune_countermeasures": []}
    findings: list[dict[str, Any]] = []
    index = 0
    while index < len(lines):
        match = _DECLARATION_KEY.match(lines[index])
        if match is None:
            index += 1
            continue
        field = match.group("key")
        inline = match.group("value").strip()
        line_number = index + 2
        if inline:
            declarations[field].extend(
                _parse_inline_declarations(
                    inline,
                    manifest=manifest,
                    field=field,
                    line=line_number,
                    findings=findings,
                )
            )
            index += 1
            continue

        index += 1
        saw_item = False
        while index < len(lines):
            candidate = lines[index]
            if _TOP_LEVEL_KEY.match(candidate):
                break
            if not candidate.strip():
                index += 1
                continue
            bullet = _BULLET.match(candidate)
            if bullet is None:
                findings.append(
                    _finding(
                        "MALFORMED_MANIFEST_DECLARATION",
                        f"{manifest} {field} contains a non-list continuation.",
                        manifest=manifest,
                        field=field,
                        line=index + 2,
                    )
                )
                index += 1
                continue
            saw_item = True
            raw = bullet.group("value").strip()
            parsed = _parse_quoted_declaration(raw)
            if parsed is None:
                if _UID_VALUE.fullmatch(raw):
                    findings.append(
                        _finding(
                            "UNQUOTED_MANIFEST_DECLARATION",
                            f"{manifest} {field} entry must be explicitly quoted.",
                            manifest=manifest,
                            field=field,
                            line=index + 2,
                            target=raw,
                        )
                    )
                    declarations[field].append(raw)
                else:
                    findings.append(
                        _finding(
                            "MALFORMED_MANIFEST_DECLARATION",
                            f"{manifest} has an invalid {field} entry.",
                            manifest=manifest,
                            field=field,
                            line=index + 2,
                        )
                    )
            else:
                declarations[field].append(parsed)
            index += 1
        if not saw_item:
            findings.append(
                _finding(
                    "MALFORMED_MANIFEST_DECLARATION",
                    f"{manifest} declares {field} without list entries.",
                    manifest=manifest,
                    field=field,
                    line=line_number,
                )
            )
    return declarations, findings


def _uses_default_agent_hosts(root_dir: str, agents_dir: str) -> bool:
    default = os.path.join(root_dir, ".agents", "agents")
    return os.path.normcase(os.path.abspath(agents_dir)) == os.path.normcase(
        os.path.abspath(default)
    )


def _prose_only_finding(name: str, content: str) -> dict[str, Any] | None:
    if _DECLARED_IMMUNITY.search(content) or _PROSE_IMMUNITY.search(content) is None:
        return None
    return _finding(
        "PROSE_ONLY_MANIFEST",
        f"{name} carries immunity evidence only in prose.",
        manifest=name,
    )


def _host_mirror_findings(root_dir: str) -> list[dict[str, Any]]:
    """Compare the four agent hosts. Identical bytes are one logical manifest."""
    findings: list[dict[str, Any]] = []
    available: list[tuple[str, Path]] = []
    for host in _AGENT_HOSTS:
        directory = Path(root_dir) / host / "agents"
        if not directory.is_dir():
            findings.append(
                _finding(
                    "MISSING_AGENT_HOST",
                    f"Agent host directory is missing: {host}/agents",
                    path=f"{host}/agents",
                    host=host,
                )
            )
            continue
        available.append((host, directory))

    by_name: dict[str, dict[str, bytes]] = {}
    for host, directory in available:
        for path in sorted(directory.glob("*.md")):
            if path.name.startswith(("_", ".")):
                continue
            try:
                by_name.setdefault(path.name, {})[host] = path.read_bytes()
            except OSError as error:
                findings.append(
                    _finding(
                        "UNREADABLE_MANIFEST",
                        f"{path.name} cannot be read from {host}: {error}",
                        manifest=path.name,
                        host=host,
                    )
                )
    present_hosts = [host for host, _directory in available]
    for name in sorted(by_name):
        blobs = by_name[name]
        distinct = {blobs.get(host) for host in present_hosts}
        if len(distinct) > 1:
            findings.append(
                _finding(
                    "HOST_MANIFEST_DIVERGENCE",
                    f"{name} differs across agent hosts.",
                    manifest=name,
                )
            )
    return findings


def _load_manifests_from_directory(
    directory: Path,
) -> tuple[dict[str, dict[str, list[str]]], list[dict[str, Any]]]:
    manifests: dict[str, dict[str, list[str]]] = {}
    findings: list[dict[str, Any]] = []
    if not directory.is_dir():
        return manifests, [
            _finding(
                "MISSING_MANIFEST_DIRECTORY",
                f"Agent manifest directory is missing: {directory}",
                path=str(directory),
            )
        ]

    for path in sorted(directory.glob("*.md")):
        if path.name.startswith(("_", ".")):
            continue
        try:
            content = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError) as error:
            findings.append(
                _finding(
                    "UNREADABLE_MANIFEST",
                    f"{path.name} cannot be read: {error}",
                    manifest=path.name,
                )
            )
            continue
        prose_finding = _prose_only_finding(path.name, content)
        if prose_finding is not None:
            findings.append(prose_finding)
        frontmatter = _frontmatter_lines(content)
        if frontmatter is None:
            findings.append(
                _finding(
                    "MANIFEST_FRONTMATTER_MISSING",
                    f"{path.name} has no delimited frontmatter.",
                    manifest=path.name,
                )
            )
            continue
        declarations, parse_findings = _parse_manifest_frontmatter(path.name, frontmatter)
        findings.extend(parse_findings)
        if declarations["attack_vectors"] or declarations["immune_countermeasures"]:
            manifests[path.name] = declarations
    return manifests, findings


def load_manifest_declarations_with_findings(
    *,
    root_dir: str,
    agents_dir: str,
) -> tuple[dict[str, dict[str, list[str]]], list[dict[str, Any]]]:
    """Parse every agent manifest and never turn a parse failure into absence."""
    if _uses_default_agent_hosts(root_dir, agents_dir):
        manifests, findings = _load_manifests_from_directory(
            Path(root_dir) / ".agents" / "agents"
        )
        return manifests, _sorted_findings([*_host_mirror_findings(root_dir), *findings])
    manifests, findings = _load_manifests_from_directory(Path(agents_dir))
    return manifests, _sorted_findings(findings)
