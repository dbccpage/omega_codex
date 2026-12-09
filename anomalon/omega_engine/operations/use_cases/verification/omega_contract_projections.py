"""Generate reviewed Rust contract projections from authoritative governance.

The manifest accounts for every Rust-local YAML file. Unreconciled entries are
explicit work, not an allowlist for milestone acceptance. ``check --require-complete``
refuses them. Neither byte parity nor a review decision proves operational law.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from copy import deepcopy
from pathlib import Path
from typing import Any, Sequence

import yaml

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_reconciliation import (
    _DuplicateYamlKey,
    _UniqueKeySafeLoader,
)

SCHEMA = "omega.contract-projections.v1"
MANIFEST = "omega_engine_governance/contracts/documentation/omega_contracts.v1.json"
GOVERNANCE = "omega_engine_governance/contracts/"
PROJECTIONS = "omega_engine_governance/contracts/contract_canonical_definitions/"
MAX_BYTES = 4 * 1024 * 1024
SUPPORTED = {"omega.contract.v1", "omega.file_contract.v1", "omega.contract.v2"}
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
COMPONENT = re.compile(r"[A-Za-z0-9_.-]+\Z")
WINDOWS_DEVICES = {"CON", "PRN", "AUX", "NUL", *(f"COM{i}" for i in range(1, 10)), *(f"LPT{i}" for i in range(1, 10))}


class ProjectionError(ValueError):
    """A manifest, input, or target failed its named projection obligation."""


def _fail(code: str, detail: str) -> None:
    raise ProjectionError(f"{code}: {detail}")


def _keys(value: Any, names: set[str], label: str) -> None:
    if type(value) is not dict or set(value) != names:
        _fail("PROJECTION_FIELDS_INVALID", label)


def _digest(value: Any, label: str) -> None:
    if type(value) is not str or not HEX64.fullmatch(value):
        _fail("PROJECTION_DIGEST_INVALID", label)


def _path(value: Any, prefix: str) -> str:
    if type(value) is not str or not value.startswith(prefix):
        _fail("PROJECTION_PATH_INVALID", repr(value))
    parts = value.split("/")
    if any(
        p in {"", ".", ".."} or not COMPONENT.fullmatch(p) or p.endswith((".", " ")) or p.split(".")[0].upper() in WINDOWS_DEVICES
        for p in parts
    ) or not value.endswith((".yaml", ".yml")):
        _fail("PROJECTION_PATH_INVALID", value)
    return value


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            _fail("PROJECTION_DUPLICATE_KEY", key)
        result[key] = value
    return result


def _reject_projection_yaml_graph(document: dict[str, Any], path: str) -> None:
    pending = [(document, 0, frozenset())]
    count = 0
    while pending:
        value, depth, ancestors = pending.pop()
        count += 1
        if depth > 64 or count > 100_000:
            _fail("PROJECTION_YAML_COMPLEXITY_REFUSED", path)
        if not isinstance(value, (dict, list)):
            continue
        if id(value) in ancestors:
            _fail("PROJECTION_YAML_CYCLE_REFUSED", path)
        if isinstance(value, dict) and any(type(key) is not str for key in value):
            _fail("PROJECTION_YAML_KEY_INVALID", path)
        children = value.values() if isinstance(value, dict) else value
        pending.extend((child, depth + 1, ancestors | {id(value)}) for child in children)


def _document(raw: bytes, path: str) -> dict[str, Any]:
    """Read pinned declaration bytes, NOT validate an operational contract.

    Existing declarations use YAML aliases for repeated prose lists. Retain that
    syntax for projection/review custody only; the operational loader's stricter
    no-alias rule is unchanged. Bound parsing and reject cycles/expanded bombs.
    """
    if len(raw) > MAX_BYTES or raw.startswith(b"\xef\xbb\xbf"):
        _fail("PROJECTION_SOURCE_INVALID", path)
    try:
        text = raw.decode("utf-8")
        for count, _ in enumerate(yaml.parse(text), 1):
            if count > 100_000:
                _fail("PROJECTION_YAML_COMPLEXITY_REFUSED", path)
        document = yaml.load(text, Loader=_UniqueKeySafeLoader)
        if type(document) is not dict:
            _fail("PROJECTION_SOURCE_INVALID", path)
        _reject_projection_yaml_graph(document, path)
        return document
    except (UnicodeDecodeError, yaml.YAMLError, _DuplicateYamlKey, RecursionError) as exc:
        raise ProjectionError(f"PROJECTION_SOURCE_INVALID: {path}: {exc}") from exc


def _reviewed_projection_entry(
    entry: Any, sources: set[str], targets: set[str], identities: set[str]
) -> None:
    _keys(entry, {"contract_id", "schema_version", "source", "projection", "source_sha256", "review"}, "entry")
    source = _path(entry["source"], GOVERNANCE)
    target = _path(entry["projection"], PROJECTIONS)
    if not source.endswith(".contract.yaml") or not target.endswith(".contract.yaml"):
        _fail("PROJECTION_CONTRACT_FILENAME", target)
    identity = entry["contract_id"]
    if (
        type(identity) is not str
        or not identity
        or identity.strip() != identity
        or type(entry["schema_version"]) is not str
        or entry["schema_version"] not in SUPPORTED
    ):
        _fail("PROJECTION_CONTRACT_IDENTITY", target)
    if source.casefold() in sources or target.casefold() in targets or identity in identities:
        _fail("PROJECTION_DUPLICATE_ENTRY", target)
    sources.add(source.casefold())
    targets.add(target.casefold())
    identities.add(identity)
    _digest(entry["source_sha256"], source)
    review = entry["review"]
    _keys(review, {"baseline_commit", "previous_projection_sha256", "decision"}, "review")
    if type(review["baseline_commit"]) is not str or not HEX40.fullmatch(review["baseline_commit"]):
        _fail("PROJECTION_REVIEW_BASELINE_INVALID", target)
    _digest(review["previous_projection_sha256"], target)
    if type(review["decision"]) is not str or review["decision"] not in {
        "IDENTICAL_DEFINITION",
        "GOVERNANCE_ADDS_RELATIONSHIPS",
        "GOVERNANCE_OMITS_NONCANONICAL_DEBATE",
        "GOVERNANCE_ADDS_DEPENDENCIES",
    }:
        _fail("PROJECTION_REVIEW_DECISION_INVALID", target)


def _unreconciled_projection_entry(entry: Any, targets: set[str]) -> None:
    _keys(entry, {"projection", "sha256", "disposition"}, "unreconciled entry")
    target = _path(entry["projection"], PROJECTIONS)
    if target.casefold() in targets:
        _fail("PROJECTION_DUPLICATE_ENTRY", target)
    targets.add(target.casefold())
    _digest(entry["sha256"], target)
    if entry["disposition"] != "RECONCILIATION_REQUIRED":
        _fail("PROJECTION_DISPOSITION_INVALID", target)


def _require_projection_order(entries: list, unresolved: list) -> None:
    for rows in (entries, unresolved):
        names = [row["projection"] for row in rows]
        if names != sorted(names, key=lambda path: path.encode("utf-8")):
            _fail("PROJECTION_ORDER_INVALID", "projection paths must be UTF-8 byte sorted")


def parse_manifest(raw: bytes) -> dict[str, Any]:
    if len(raw) > MAX_BYTES or raw.startswith(b"\xef\xbb\xbf"):
        _fail("PROJECTION_MANIFEST_ENCODING_OR_SIZE", "UTF-8 without BOM, at most 4 MiB")
    try:
        payload = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique_object)
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError) as exc:
        raise ProjectionError(f"PROJECTION_MANIFEST_INVALID: {exc}") from exc
    _keys(payload, {"schema", "authority_effect", "entries", "unreconciled"}, "manifest")
    if payload["schema"] != SCHEMA or payload["authority_effect"] != "None":
        _fail("PROJECTION_MANIFEST_IDENTITY", "schema or authority effect")
    entries, unresolved = payload["entries"], payload["unreconciled"]
    if type(entries) is not list or not entries or type(unresolved) is not list:
        _fail("PROJECTION_POPULATION_INVALID", "nonempty reviewed entries required")
    targets: set[str] = set()
    sources: set[str] = set()
    identities: set[str] = set()
    for entry in entries:
        _reviewed_projection_entry(entry, sources, targets, identities)
    for entry in unresolved:
        _unreconciled_projection_entry(entry, targets)
    _require_projection_order(entries, unresolved)
    return payload


def _safe_file(root: Path, relative: str, *, allow_missing: bool = False) -> Path:
    current = root
    # Reject symlinks/junctions even when their resolved target is inside root.
    for part in relative.split("/"):
        current = current / part
        if current.is_symlink() or current.is_junction():
            _fail("PROJECTION_LINK_REFUSED", relative)
    if not current.resolve().is_relative_to(root):
        _fail("PROJECTION_INPUT_MISSING_OR_ESCAPED", relative)
    if not current.is_file() and not (allow_missing and not current.exists() and current.parent.is_dir()):
        _fail("PROJECTION_INPUT_MISSING_OR_ESCAPED", relative)
    return current


def _read(root: Path, relative: str) -> bytes:
    path = _safe_file(root, relative)
    with path.open("rb") as stream:
        raw = stream.read(MAX_BYTES + 1)
    if len(raw) > MAX_BYTES:
        _fail("PROJECTION_INPUT_TOO_LARGE", relative)
    return raw


def _population(root: Path) -> set[str]:
    base = root / PROJECTIONS
    if not base.is_dir():
        _fail("PROJECTION_CORPUS_MISSING", PROJECTIONS)
    found: set[str] = set()
    for directory, dirs, files in base.walk(follow_symlinks=False):
        for name in [*dirs, *files]:
            path = directory / name
            if path.is_symlink() or path.is_junction():
                _fail("PROJECTION_LINK_REFUSED", str(path))
        for name in files:
            if name.lower().endswith((".yaml", ".yml")):
                relative = (directory / name).relative_to(root).as_posix()
                _path(relative, PROJECTIONS)
                found.add(relative)
    if not found:
        _fail("PROJECTION_CORPUS_EMPTY", PROJECTIONS)
    return found


def inspect(root: Path, *, check_targets: bool = True) -> tuple[dict[str, Any], list[tuple[Path, bytes]]]:
    root = root.resolve()
    manifest = parse_manifest(_read(root, MANIFEST))
    declared = {row["projection"] for row in manifest["entries"] + manifest["unreconciled"]}
    actual = _population(root)
    missing = declared - actual
    creatable = {row["projection"] for row in manifest["entries"]} if not check_targets else set()
    if actual - declared or missing - creatable:
        _fail("PROJECTION_POPULATION_MISMATCH", f"unaccounted={sorted(actual-declared)}; missing={sorted(declared-actual)}")
    writes: list[tuple[Path, bytes]] = []
    for entry in manifest["entries"]:
        raw = _read(root, entry["source"])
        if hashlib.sha256(raw).hexdigest() != entry["source_sha256"]:
            _fail("PROJECTION_SOURCE_DIGEST_MISMATCH", entry["source"])
        document = _document(raw, entry["source"])
        if document.get("contract_id") != entry["contract_id"] or document.get("schema_version") != entry["schema_version"]:
            _fail("PROJECTION_SOURCE_IDENTITY_MISMATCH", entry["source"])
        target = _safe_file(root, entry["projection"], allow_missing=not check_targets)
        if check_targets and _read(root, entry["projection"]) != raw:
            _fail("PROJECTION_STALE", entry["projection"])
        writes.append((target, raw))
    for entry in manifest["unreconciled"]:
        if hashlib.sha256(_read(root, entry["projection"])).hexdigest() != entry["sha256"]:
            _fail("PROJECTION_UNRECONCILED_INPUT_CHANGED", entry["projection"])
    return manifest, writes


def _only_added_dependencies(before: dict[str, Any], after: dict[str, Any]) -> bool:
    """An explicit metadata extension, not permission to change behavioral law.

    Existing dependency order is preserved; no removal, duplicates or self edge.
    Runtime import/registry gates independently check resolution and actual use.
    This structural review does not prove the new dependency is implemented.
    """
    prior, current = deepcopy(before), deepcopy(after)
    try:
        old = prior["descriptor"]["dependencies"]["contracts"]
        new = current["descriptor"]["dependencies"]["contracts"]
    except (KeyError, TypeError):
        return False
    for values in (old, new):
        if type(values) is not list or any(
            type(value) is not str
            or re.fullmatch(r"urn:omega:[A-Za-z0-9_:.-]+", value) is None
            or value == before.get("contract_id")
            for value in values
        ):
            return False
        if len(values) != len(set(values)):
            return False
    if not set(old) < set(new) or [value for value in new if value in old] != old:
        return False
    current["descriptor"]["dependencies"]["contracts"] = old
    return current == prior


def verify_review(root: Path) -> int:
    """Replay the structural decision against pinned Git objects, not current targets.

    This checks the named structural decision only, not relationship enforcement.
    Build-time checks need no Git history; this review-custody gate does.
    """
    from anomalon.omega_engine.operations.use_cases.verification import (
        symbol_game_attack_surface as git_objects,
    )

    root = root.resolve()
    manifest, _ = inspect(root)
    trees: dict[str, Any] = {}
    with git_objects._BatchBlobReader(root) as reader:
        for entry in manifest["entries"]:
            review = entry["review"]
            commit = git_objects.resolve_commit(root, review["baseline_commit"])
            if commit not in trees:
                trees[commit] = git_objects._tree_entries(root, commit)
            old = trees[commit].get(entry["projection"])
            if old is None or old.object_type != "blob":
                _fail("PROJECTION_REVIEW_SOURCE_MISSING", entry["projection"])
            before = reader.read(old.oid)
            if hashlib.sha256(before).hexdigest() != review["previous_projection_sha256"]:
                _fail("PROJECTION_REVIEW_DIGEST_MISMATCH", entry["projection"])
            before_document = _document(before, entry["projection"])
            after_document = _document(_read(root, entry["source"]), entry["source"])
            if review["decision"] == "IDENTICAL_DEFINITION":
                valid = before_document == after_document
            elif review["decision"] == "GOVERNANCE_ADDS_DEPENDENCIES":
                valid = _only_added_dependencies(before_document, after_document)
            elif review["decision"] == "GOVERNANCE_OMITS_NONCANONICAL_DEBATE":
                # Keep the old raw blob pinned above. Only a block explicitly
                # excluded from contract law may be absent from the projection.
                debate = before_document.pop("nomos_debate_NOT_CANONICAL", None)
                valid = (
                    isinstance(debate, dict)
                    and bool(debate.get("not_part_of_contract_law"))
                    and debate.get("authority_effect") == "none"
                    and "nomos_debate_NOT_CANONICAL" not in after_document
                    and before_document == after_document
                )
            else:
                relationships = after_document.pop("relationships", None)
                valid = "relationships" not in before_document and isinstance(relationships, dict) and bool(relationships) and before_document == after_document
            if not valid:
                _fail("PROJECTION_REVIEW_DECISION_MISMATCH", entry["projection"])
    return len(manifest["entries"])


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "generate", "review-check"))
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args(argv)
    try:
        manifest, writes = inspect(args.root, check_targets=args.action != "generate")
        if args.require_complete and manifest["unreconciled"]:
            _fail("PROJECTION_RECONCILIATION_INCOMPLETE", str(len(manifest["unreconciled"])))
        if args.action == "review-check":
            verify_review(args.root)
        if args.action == "generate":
            # Validate every input before modifying any projection. Sources and
            # unresolved targets are never written; only reviewed targets change.
            for path, raw in writes:
                if not path.exists() or path.read_bytes() != raw:
                    path.write_bytes(raw)
        print(json.dumps({"integrity": "PASS", "reviewed_projections": len(writes), "unreconciled": len(manifest["unreconciled"]), "reconciliation": "INCOMPLETE" if manifest["unreconciled"] else "COMPLETE", "operational_validation": "NOT_PERFORMED", "authority_effect": "None"}, sort_keys=True))
        return 0
    except (ProjectionError, OSError, ValueError) as exc:
        print(json.dumps({"integrity": "REFUSED", "error": str(exc), "authority_effect": "None"}, sort_keys=True), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
