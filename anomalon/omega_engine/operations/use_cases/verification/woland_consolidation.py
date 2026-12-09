"""Replay the research-package retirement census and reject live old imports.

This proves file custody and canonical routing, not semantic equivalence between
research stages and Woland acts, and never grants execution or ACCEPT authority.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import subprocess
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.verification import (
    woland_forward_custody as forward,
)

BASE = "ccbe11fcfa66333500c926e30fb4dccd02999c3b"
OLD_ROOT = "omega_engine_agentic_research_swarm"
RETIRED_ROOTS = (
    OLD_ROOT,
    OLD_ROOT + "_host",
    "omega_engine." + OLD_ROOT,
    "omega_engine." + OLD_ROOT + "_host",
    "oears_host",
    "omega_engine_agentic_woland_swarm",
    "omega_engine.omega_engine_agentic_woland_swarm",
)
MANIFEST = (
    "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/woland_consolidation_20260906.json"
)
FORWARD_EVENT = (
    "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/"
    "woland_live_residual_forward_custody_20260906.json"
)
RETIRED_MODULES = RETIRED_ROOTS + (
    forward.OLD_SOURCE.removesuffix(".py").replace("/", "."),
)
REPO_ROOT = Path(__file__).resolve().parents[3]


def git(root: Path, *args: str) -> bytes:
    return subprocess.run(
        ["git", "-C", str(root), *args], check=True, capture_output=True
    ).stdout


def destination(source: str) -> str | None:
    """Total mapping over the pinned old tree; unknown categories fail closed."""
    relative = source.removeprefix(OLD_ROOT + "/")
    if relative == source:
        raise ValueError(f"not a research source: {source}")
    if relative in {"__init__.py", "infrastructure/providers/__init__.py"}:
        return None
    if relative.startswith("infrastructure/providers/"):
        leaf = relative.rsplit("/", 1)[1]
        if leaf == "stage_routes.py":
            return "omega_engine_woland/infrastructure/research/stage_routes.py"
        if leaf in {"types.py", "allowlist.py", "budget.py"}:
            return "omega_engine_woland/domain/providers/" + leaf
        if leaf in {
            "gateway.py",
            "anthropic_messages.py",
            "openai_compat.py",
            "ollama_local.py",
        }:
            return "omega_engine_woland/infrastructure/providers/" + leaf
        raise ValueError(f"unmapped provider: {source}")
    layer, separator, leaf = relative.partition("/")
    if not separator or layer not in {
        "domain",
        "use_cases",
        "infrastructure",
        "entrypoints",
        "tests",
        "program_profiles",
        "_docs",
    }:
        raise ValueError(f"unmapped research source: {source}")
    return f"omega_engine_woland/{layer}/research/{leaf}"


def census(root: Path) -> dict:
    lines = git(root, "ls-tree", "-r", BASE, "--", OLD_ROOT).decode().splitlines()
    if not lines:
        raise ValueError("empty original research census")
    entries = []
    for line in lines:
        metadata, source = line.split("\t", 1)
        blob = metadata.split()[2]
        target = destination(source)
        payload = git(root, "cat-file", "blob", blob)
        entries.append(
            {
                "source": source,
                "source_git_blob": blob,
                "source_sha256": hashlib.sha256(payload).hexdigest(),
                "destination": target,
                "disposition": "relocated" if target else "retired-alias-initializer",
            }
        )
    return {
        "schema": "omega.woland.consolidation.v1",
        "authority_effect": "None",
        "source_revision": BASE,
        "nonclaims": [
            "No live-provider, ACCEPT, licensing, or merge/apply authorization.",
            "No equivalence proof between research stages and seven-act Woland.",
            "No claim that the original M1-M5 campaign is complete.",
        ],
        "entries": entries,
    }


def retired(module: str) -> bool:
    return any(
        module == root or module.startswith(root + ".") for root in RETIRED_MODULES
    )


def legacy_imports(source: str, filename: str) -> list[str]:
    findings = []
    for node in ast.walk(ast.parse(source, filename=filename)):
        names = []
        if isinstance(node, ast.Import):
            names = [alias.name for alias in node.names]
        elif isinstance(node, ast.ImportFrom):
            module = node.module or ""
            names = (
                [module]
                if retired(module)
                else [module + "." + alias.name for alias in node.names]
            )
        elif isinstance(node, ast.Call) and node.args:
            function = node.func
            name = (
                function.id
                if isinstance(function, ast.Name)
                else (function.attr if isinstance(function, ast.Attribute) else "")
            )
            if name in {"import_module", "__import__"}:
                value = node.args[0]
                if isinstance(value, ast.Constant) and isinstance(value.value, str):
                    names = [value.value]
        for name in names:
            if retired(name):
                findings.append(f"{filename}:{node.lineno}: retired import {name}")
    return findings


def _load_forward_targets(root: Path, expected: dict) -> tuple[dict, str | None]:
    forward_targets = {}
    if any(entry["destination"] == forward.OLD_SOURCE for entry in expected["entries"]):
        try:
            event = forward.decode_forward_custody_event(
                (root / FORWARD_EVENT).read_text(encoding="utf-8")
            )
            forward.validate_forward_custody(root, event)
        except (OSError, ValueError, RecursionError) as exc:
            return {}, f"forward custody refused: {exc}"
        forward_targets[forward.OLD_SOURCE] = forward.NEW_SOURCE
    return forward_targets, None


def _destination_findings(root: Path, expected: dict, forward_targets: dict) -> list[str]:
    findings = []
    targets = [
        forward_targets.get(entry["destination"], entry["destination"])
        for entry in expected["entries"]
        if entry["destination"]
    ]
    if len(targets) != len(set(targets)):
        findings.append("multiple sources map to one target")
    for entry in expected["entries"]:
        if (root / entry["source"]).exists():
            findings.append(f"retired source remains: {entry['source']}")
        target = forward_targets.get(entry["destination"], entry["destination"])
        if target and not (root / target).is_file():
            findings.append(f"missing migrated file: {target}")
        elif target and target.endswith(".yaml"):
            digest = hashlib.sha256((root / target).read_bytes()).hexdigest()
            if digest != entry["source_sha256"]:
                findings.append(
                    f"profile data changed without data migration: {target}"
                )
    return findings


def _tree_findings(root: Path, paths: list[str], retired_sources: set[str]) -> list[str]:
    findings = []
    retired_paths = tuple(module.replace(".", "/") for module in RETIRED_MODULES)
    for name in paths:
        path = root / name
        # Only pinned retirements and the object-validated forward predecessor
        # account for tracked deletions; every other missing file still refuses.
        if name in retired_sources:
            continue
        if not path.is_file():
            findings.append(f"listed source is not a readable file: {name}")
            continue
        if any(
            name == prefix + ".py" or name.startswith(prefix + "/")
            for prefix in retired_paths
        ):
            findings.append(f"retired package file: {name}")
        if name.endswith(".py") and not name.startswith(
            "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/"
        ):
            findings.extend(legacy_imports(path.read_text(encoding="utf-8-sig"), name))
    return findings


def verify(root: Path, manifest: dict) -> list[str]:
    expected = census(root)
    findings = []
    if manifest != expected:
        findings.append("migration manifest differs from pinned source census")
    forward_targets, refusal = _load_forward_targets(root, expected)
    if refusal:
        findings.append(refusal)
    findings.extend(_destination_findings(root, expected, forward_targets))
    names = git(root, "ls-files", "--cached", "--others", "--exclude-standard", "-z")
    paths = sorted(set(names.decode().split("\0")) - {""})
    retired_sources = {entry["source"] for entry in expected["entries"]} | set(
        forward_targets
    )
    findings.extend(_tree_findings(root, paths, retired_sources))
    return findings


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-manifest", action="store_true")
    args = parser.parse_args()
    manifest_path = REPO_ROOT / MANIFEST
    if args.write_manifest:
        manifest_path.write_text(
            json.dumps(census(REPO_ROOT), indent=2) + "\n", encoding="utf-8"
        )
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    findings = verify(REPO_ROOT, manifest)
    for finding in findings:
        print(finding)
    print(
        f"{len(manifest['entries'])} source dispositions; {len(findings)} findings; AuthorityEffect: None"
    )
    print(
        "Forward capsule checks selected Git object/path content and current path continuity; "
        "not current-HEAD ancestry, a merge-mode requirement, or a Python byte freeze."
    )
    return bool(findings)


if __name__ == "__main__":
    raise SystemExit(main())
