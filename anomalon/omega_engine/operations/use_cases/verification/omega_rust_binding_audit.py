"""Supply the strict native binding checker with a complete pinned Git inventory.

No source inventory is inferred from binding rows, a checkout, or a percentage.
Every Rust source and every governance YAML document is accounted for. Non-file
documents retain their separate validation obligations. This is a static audit,
not behavioral enforcement, ownership approval, or campaign completion.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any

import tomllib

from omega_engine_governance.contracts.contract_corpus import (
    MAX_DOCUMENT_BYTES,
    corpus_item_from_bytes,
)
from anomalon.omega_engine.operations.use_cases.verification import (
    symbol_game_attack_surface as git_objects,
)
from anomalon.omega_engine.operations.use_cases.verification.windows_campaign_preflight import (
    utc_now,
)

SCHEMA = "omega.git-source-binding-input.v1"
GENERATOR_VERSION = "1.0.0"
GOVERNANCE = "omega_engine_governance/contracts/"
WORKSPACE = "omega_engine/crates_rs/"
MAX_INPUT_BYTES = 64 * 1024 * 1024
DEFAULT_BINDINGS = (
    GOVERNANCE + "contracts_omega_engine_crates/omega_contracts/"
    "reviewed_source_bindings.v1.json"
)
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
BINDING_FIELDS = {
    "document", "contract_id", "declared_file", "source", "owner",
    "document_sha256", "source_sha256",
}


class BindingAuditError(ValueError):
    """Named input, provenance, or native-transport refusal."""


def canonical_bytes(value: Any) -> bytes:
    return json.dumps(
        value, sort_keys=True, ensure_ascii=False, separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise BindingAuditError(f"DUPLICATE_JSON_KEY:{key}")
        result[key] = value
    return result


def _reject_constant(value):
    raise BindingAuditError(f"NONFINITE_JSON_NUMBER:{value}")


def _json(raw: bytes):
    return json.loads(
        raw.decode("utf-8"), object_pairs_hook=_unique_object,
        parse_constant=_reject_constant,
    )


def _regular(entry, *, limit: int) -> None:
    if entry.object_type != "blob" or entry.mode not in {"100644", "100755"}:
        raise BindingAuditError(f"REGULAR_GIT_BLOB_REQUIRED:{entry.path}")
    if entry.byte_count is None or entry.byte_count > limit:
        raise BindingAuditError(f"GIT_BLOB_SIZE_REFUSED:{entry.path}")


def _identity(entry, raw: bytes) -> dict[str, Any]:
    if len(raw) != entry.byte_count:
        raise BindingAuditError(f"GIT_BLOB_SIZE_MISMATCH:{entry.path}")
    return {
        "path": entry.path, "mode": entry.mode, "blob_oid": entry.oid,
        "sha256": sha256(raw), "bytes": len(raw),
    }


def _cargo_owner(path: str, manifests: dict[str, Any]) -> str:
    # A package name is observed metadata, not review approval or Cargo's
    # effective compilation graph. Shared and external sources stay unresolved.
    for directory in PurePosixPath(path).parents:
        manifest = manifests.get(str(directory / "Cargo.toml"))
        if manifest is not None:
            package = manifest.get("package", {})
            name = package.get("name") if isinstance(package, dict) else None
            if isinstance(name, str) and name.strip():
                return name
    return ""


def _selected_binding_paths(entries, bindings_path: str):
    rust_paths = sorted(path for path in entries if path.lower().endswith(".rs"))
    document_paths = sorted(
        path for path in entries
        if path.startswith(GOVERNANCE) and path.lower().endswith((".yaml", ".yml"))
    )
    if not rust_paths or not document_paths:
        raise BindingAuditError("EMPTY_RUST_OR_GOVERNANCE_SCOPE")
    if bindings_path not in entries:
        raise BindingAuditError("BINDINGS_MANIFEST_MISSING_FROM_PINNED_TREE")
    if not bindings_path.startswith(GOVERNANCE):
        raise BindingAuditError("GOVERNANCE_BINDINGS_MANIFEST_REQUIRED")
    manifest_paths = sorted({
        str(directory / "Cargo.toml")
        for path in rust_paths for directory in PurePosixPath(path).parents
        if str(directory / "Cargo.toml") in entries
    })
    return rust_paths, document_paths, manifest_paths


def _refuse_oversized_population(entries, paths) -> None:
    # u8-array wire encoding uses at least two bytes per raw source byte.
    # Bound gross input size before allocating the payload, then check its exact
    # serialized size below. A refusal never silently narrows the population.
    if sum(entries[path].byte_count for path in paths) > MAX_INPUT_BYTES // 2:
        raise BindingAuditError("INPUT_POPULATION_SIZE_REFUSED")


def _read_cargo_manifests(reader, entries, manifest_paths):
    manifests = {}
    manifest_index = []
    for path in manifest_paths:
        raw = reader.read(entries[path].oid)
        manifest_index.append(_identity(entries[path], raw))
        try:
            manifests[path] = tomllib.loads(raw.decode("utf-8"))
        except (ValueError, UnicodeError) as error:
            raise BindingAuditError(f"CARGO_MANIFEST_INVALID:{path}") from error
    return manifests, manifest_index


def _read_reviewed_bindings(reader, entries, bindings_path):
    mapping_raw = reader.read(entries[bindings_path].oid)
    binding_identity = _identity(entries[bindings_path], mapping_raw)
    bindings = _json(mapping_raw)
    if not isinstance(bindings, list):
        raise BindingAuditError("BINDINGS_ARRAY_REQUIRED")
    if any(
        not isinstance(row, dict) or set(row) != BINDING_FIELDS
        or any(type(value) is not str for value in row.values())
        for row in bindings
    ):
        raise BindingAuditError("REVIEWED_BINDING_SHAPE_REFUSED")
    return bindings, binding_identity


def _read_rust_sources(reader, entries, rust_paths, manifests):
    sources, source_index = [], []
    for path in rust_paths:
        raw = reader.read(entries[path].oid)
        owner = _cargo_owner(path, manifests)
        sources.append({"path": path, "owner": owner, "bytes": list(raw)})
        source_index.append({
            **_identity(entries[path], raw), "observed_package": owner or None,
            "owner_state": "OBSERVED_NOT_APPROVED" if owner else "UNRESOLVED",
            "location": "CANONICAL_WORKSPACE" if path.startswith(WORKSPACE) else "EXTERNAL_RUST",
        })
    return sources, source_index


def _document_selection_finding(path: str, item, schema):
    if item.parse_error:
        return {"path": path, "code": "DOCUMENT_PARSE_REFUSED", "detail": item.parse_error}
    if schema is None and path.endswith(".contract.yaml"):
        return {"path": path, "code": "CONTRACT_SCHEMA_REQUIRED", "detail": "no typed operational schema"}
    if (
        path.endswith(".contract.yaml")
        and schema not in {"omega.contract.v1", "omega.contract.v2", "omega.file_contract.v1"}
    ):
        return {"path": path, "code": "OPERATIONAL_SCHEMA_UNSUPPORTED", "detail": schema}
    return None


def _read_governance_documents(reader, entries, document_paths):
    documents, document_index, findings = [], [], []
    for path in document_paths:
        raw = reader.read(entries[path].oid)
        item = corpus_item_from_bytes(Path(path), raw, display_root=Path(GOVERNANCE))
        schema = item.parsed.get("schema_version") if item.parsed else None
        schema = schema if isinstance(schema, str) else None
        file_candidate = (
            bool(item.parse_error)
            or bool(schema and schema.startswith("omega.file_contract."))
            or bool(item.parsed and "file" in item.parsed and "crate" in item.parsed)
        )
        if file_candidate:
            documents.append({"path": path, "bytes": list(raw)})
        finding = _document_selection_finding(path, item, schema)
        if finding is not None:
            findings.append(finding)
        document_index.append({
            **_identity(entries[path], raw), "schema_version": schema,
            "binding_selection": "SUPPLIED_TO_NATIVE" if file_candidate else "NOT_A_FILE_BINDING",
            "validation_state": "NOT_OPERATIONALLY_VALIDATED",
            "declared_tests": item.parsed.get("required_tests", []) if item.parsed else None,
        })
    return documents, document_index, findings


def prepare_input(root: Path, source_commit: str, bindings_path: str = DEFAULT_BINDINGS):
    """Read all selected objects, preserving invalid documents for native refusal."""
    if not HEX40.fullmatch(source_commit):
        raise BindingAuditError("EXACT_SOURCE_COMMIT_REQUIRED")
    commit = git_objects.resolve_commit(root, source_commit)
    entries = git_objects._tree_entries(root, commit)
    rust_paths, document_paths, manifest_paths = _selected_binding_paths(
        entries, bindings_path
    )
    for path in [*document_paths, *manifest_paths, bindings_path]:
        _regular(entries[path], limit=MAX_DOCUMENT_BYTES)
    for path in rust_paths:
        _regular(entries[path], limit=MAX_INPUT_BYTES // 4)
    _refuse_oversized_population(
        entries, set(rust_paths + document_paths + manifest_paths + [bindings_path])
    )

    with git_objects._BatchBlobReader(root) as reader:
        manifests, manifest_index = _read_cargo_manifests(reader, entries, manifest_paths)
        bindings, binding_identity = _read_reviewed_bindings(reader, entries, bindings_path)
        sources, source_index = _read_rust_sources(reader, entries, rust_paths, manifests)
        documents, document_index, findings = _read_governance_documents(
            reader, entries, document_paths
        )

    raw_input = canonical_bytes({"documents": documents, "sources": sources, "bindings": bindings})
    if len(raw_input) > MAX_INPUT_BYTES:
        raise BindingAuditError("SERIALIZED_INPUT_SIZE_REFUSED")
    inventory = {
        "schema_version": SCHEMA, "generator_version": GENERATOR_VERSION,
        "authority_effect": "None", "source_commit": commit,
        "source_tree": git_objects._tree_sha(root, commit),
        "input_sha256": sha256(raw_input), "input_bytes": len(raw_input),
        "sources": source_index, "governance_documents": document_index,
        "cargo_manifests": manifest_index, "bindings_manifest": binding_identity,
        "reviewed_bindings": bindings,
        "counts": {"rust_sources": len(sources), "governance_yaml": len(document_index),
                   "native_documents": len(documents), "bindings": len(bindings)},
        "selection_findings": findings,
        "nonclaim": "Complete declared Git-object inputs; neither ownership approval nor operational enforcement.",
    }
    return inventory, raw_input


def _require_native_schema(result, raw_input: bytes):
    if (not isinstance(result, dict) or set(result) != {
            "schema_version", "authority_effect", "input_sha256", "static_bindings_complete", "audit"}
            or result.get("schema_version") != "omega.source-binding.command-outcome.v1"):
        raise BindingAuditError("NATIVE_OUTPUT_SCHEMA_REFUSED")
    if result.get("authority_effect") != "None" or result.get("input_sha256") != sha256(raw_input):
        raise BindingAuditError("NATIVE_OUTPUT_BINDING_REFUSED")
    report = result.get("audit")
    if not isinstance(report, dict) or report.get("authority_effect") != "None":
        raise BindingAuditError("NATIVE_AUDIT_REQUIRED")
    if (set(report) != {"schema", "authority_effect", "supplied_documents", "supplied_sources",
                       "supplied_bindings", "scope", "documents", "sources", "checked_bindings",
                       "findings", "execution_obligations", "behavioral_validation", "relationship_validation"}
            or report.get("schema") != "omega.static-source-binding-audit.v1"
            or report.get("scope") != "CALLER_SUPPLIED_RUST_SOURCE_INVENTORY"):
        raise BindingAuditError("NATIVE_AUDIT_SCHEMA_REFUSED")
    return report


def _supplied_record_matches(observed, source, index, inventory, binding_key) -> bool:
    return (
        isinstance(observed, dict) and set(observed) == {
            "input_index", "path", "observed_sha256", "byte_count", "reviewed_binding_count"}
        and type(observed.get("input_index")) is int
        and observed.get("input_index") == index
        and observed.get("path") == source["path"]
        and observed.get("observed_sha256") == source["sha256"]
        and type(observed.get("byte_count")) is int
        and observed.get("byte_count") == source["bytes"]
        and type(observed.get("reviewed_binding_count")) is int
        and observed["reviewed_binding_count"] == sum(
            row[binding_key] == source["path"] for row in inventory["reviewed_bindings"])
    )


def _match_supplied_population(records, expected, binding_key, inventory) -> None:
    if not isinstance(records, list) or len(records) != len(expected):
        raise BindingAuditError("NATIVE_POPULATION_MISMATCH")
    for index, (observed, source) in enumerate(zip(records, expected, strict=True)):
        if not _supplied_record_matches(observed, source, index, inventory, binding_key):
            raise BindingAuditError("NATIVE_ACCOUNTING_MISMATCH")


def _match_supplied_records(report, inventory, documents) -> None:
    for records, expected, binding_key in (
        (report.get("sources"), inventory["sources"], "source"),
        (report.get("documents"), documents, "document"),
    ):
        _match_supplied_population(records, expected, binding_key, inventory)


def _require_native_counts(report, result, inventory, exit_code: int):
    counts = inventory["counts"]
    if (any(type(report.get(key)) is not int for key in
            ("supplied_sources", "supplied_documents", "supplied_bindings"))
            or report.get("supplied_sources") != counts["rust_sources"]
            or report.get("supplied_documents") != counts["native_documents"]
            or report.get("supplied_bindings") != counts["bindings"]):
        raise BindingAuditError("NATIVE_DECLARED_COUNTS_MISMATCH")
    complete = result.get("static_bindings_complete")
    if type(complete) is not bool or exit_code != (0 if complete else 1):
        raise BindingAuditError("NATIVE_EXIT_VERDICT_MISMATCH")
    if (report.get("behavioral_validation") != "NOT_PERFORMED"
            or report.get("relationship_validation") != "NOT_PERFORMED"):
        raise BindingAuditError("NATIVE_SCOPE_OVERCLAIM")
    return complete, counts


def _require_finding_shapes(report, inventory, complete, counts):
    findings = report.get("findings")
    checked = report.get("checked_bindings")
    if not isinstance(findings, list) or not isinstance(checked, list):
        raise BindingAuditError("NATIVE_FINDING_VERDICT_MISMATCH")
    if any(not isinstance(row, dict) or set(row) != {"code", "path", "detail"}
           or any(type(value) is not str for value in row.values()) for row in findings):
        raise BindingAuditError("NATIVE_FINDING_SHAPE_REFUSED")
    keys = ("document", "contract_id", "source", "document_sha256", "source_sha256")
    if any(not isinstance(row, dict) or set(row) != set(keys)
           or any(type(value) is not str for value in row.values()) for row in checked):
        raise BindingAuditError("NATIVE_CHECKED_BINDING_SHAPE_REFUSED")
    reviewed = Counter(
        tuple(row.get(key) for key in keys) for row in inventory["reviewed_bindings"]
    )
    observed_checked = Counter(tuple(row.get(key) for key in keys) for row in checked)
    if observed_checked - reviewed:
        raise BindingAuditError("NATIVE_UNREVIEWED_CHECKED_BINDING")
    expected_complete = (
        not findings and counts["native_documents"] > 0 and counts["rust_sources"] > 0
        and len(checked) == counts["native_documents"] == counts["rust_sources"] == counts["bindings"]
    )
    if complete != expected_complete:
        raise BindingAuditError("NATIVE_COVERAGE_VERDICT_MISMATCH")
    return findings


def _observed_obligations(obligations, documents):
    if not isinstance(obligations, list):
        raise BindingAuditError("NATIVE_EXECUTION_OBLIGATIONS_REQUIRED")
    observed = Counter()
    for row in obligations:
        if (not isinstance(row, dict) or set(row) != {"document_index", "document", "test", "state"}
                or type(row.get("document_index")) is not int
                or not 0 <= row["document_index"] < len(documents)
                or row.get("document") != documents[row["document_index"]]["path"]
                or type(row.get("test")) is not str
                or row.get("state") != "EXECUTION_EVIDENCE_NOT_SUPPLIED"):
            raise BindingAuditError("NATIVE_EXECUTION_OBLIGATION_REFUSED")
        observed[(row["document_index"], row["document"], row["test"])] += 1
    return observed


def _expected_obligations(documents, findings):
    expected = Counter()
    unparsed = {
        row["path"] for row in findings
        if row["code"] in {"INVALID_DOCUMENT", "UNSUPPORTED_SCHEMA", "DOCUMENT_TOO_LARGE"}
    }
    for index, document in enumerate(documents):
        tests = document["declared_tests"]
        if document["path"] in unparsed:
            continue  # A named rejected document cannot silently become complete.
        if document["schema_version"] != "omega.file_contract.v1" or not isinstance(tests, list):
            raise BindingAuditError("NATIVE_DOCUMENT_REFUSAL_MISSING")
        if any(type(test) is not str for test in tests):
            raise BindingAuditError("NATIVE_DOCUMENT_REFUSAL_MISSING")
        expected.update((index, document["path"], test) for test in tests)
    return expected


def validate_native_output(inventory, raw_input: bytes, output: bytes, exit_code: int):
    """Bind the native report to independently enumerated paths and raw digests."""
    result = _json(output)
    report = _require_native_schema(result, raw_input)
    documents = [
        row for row in inventory["governance_documents"]
        if row["binding_selection"] == "SUPPLIED_TO_NATIVE"
    ]
    _match_supplied_records(report, inventory, documents)
    complete, counts = _require_native_counts(report, result, inventory, exit_code)
    findings = _require_finding_shapes(report, inventory, complete, counts)
    observed = _observed_obligations(report.get("execution_obligations"), documents)
    if observed != _expected_obligations(documents, findings):
        raise BindingAuditError("NATIVE_EXECUTION_OBLIGATION_POPULATION_MISMATCH")
    return result


def _runner_context(root: Path) -> dict[str, Any]:
    return {
        "commit": git_objects.resolve_commit(root, "HEAD"),
        "tracked_status": git_objects._git(root, [
            "status", "--porcelain=v1", "--untracked-files=no"]).decode("utf-8"),
        "runner_sha256": sha256(Path(__file__).read_bytes()),
    }


def _invoke_native(native: Path, raw_input: bytes):
    try:
        completed = subprocess.run(
            [str(native.resolve())], input=raw_input, capture_output=True, timeout=300, check=False
        )
        return completed.returncode, completed.stdout, completed.stderr, None
    except subprocess.TimeoutExpired as error:
        return None, error.stdout or b"", error.stderr or b"", "TIMEOUT"
    except OSError as error:
        return None, b"", str(error).encode("utf-8"), "PRODUCER_UNAVAILABLE"


def _classify_native_receipt(receipt, inventory, raw_input, stdout, exit_code, producer_failure):
    try:
        if producer_failure:
            raise BindingAuditError(producer_failure)
        result = validate_native_output(inventory, raw_input, stdout, exit_code)
        complete = result["static_bindings_complete"] and not inventory["selection_findings"]
        receipt["status"] = "STATIC_COMPLETE" if complete else "STATIC_INCOMPLETE"
        receipt["finding_counts"] = dict(sorted(
            Counter(row["code"] for row in result["audit"]["findings"]).items()
        ))
        receipt["selection_findings"] = inventory["selection_findings"]
    except (ValueError, KeyError, TypeError) as error:
        receipt["error"] = str(error)


def _guard_native_integrity(receipt, native: Path, expected_digest: str, root: Path, runner_before):
    try:
        binary_unchanged = sha256(native.read_bytes()) == expected_digest
    except OSError:
        binary_unchanged = False
    if not binary_unchanged:
        receipt["status"] = "INTEGRITY_REFUSED"
        receipt["error"] = "NATIVE_BINARY_CHANGED_DURING_EXECUTION"
    receipt["runner_context_after"] = _runner_context(root)
    if receipt["runner_context_after"] != runner_before:
        receipt["status"] = "INTEGRITY_REFUSED"
        receipt["error"] = "RUNNER_CHECKOUT_CHANGED_DURING_EXECUTION"


def run(root: Path, commit: str, bindings: str, native: Path, expected_digest: str, output: Path) -> int:
    if output.exists() or output.resolve().is_relative_to(root.resolve()):
        raise BindingAuditError("NEW_EXTERNAL_OUTPUT_DIRECTORY_REQUIRED")
    if not HEX64.fullmatch(expected_digest) or sha256(native.read_bytes()) != expected_digest:
        raise BindingAuditError("NATIVE_BINARY_DIGEST_MISMATCH")
    runner_before = _runner_context(root)
    inventory, raw_input = prepare_input(root, commit, bindings)
    output.mkdir(parents=True)
    (output / "inventory.json").write_bytes(canonical_bytes(inventory) + b"\n")
    (output / "native.stdin.json").write_bytes(raw_input)
    started = utc_now()
    exit_code, stdout, stderr, producer_failure = _invoke_native(native, raw_input)
    finished = utc_now()
    for suffix, raw in (("stdout", stdout), ("stderr", stderr)):
        (output / f"native.{suffix}.log").write_bytes(raw)
    receipt = {
        "schema_version": "omega.source-binding.execution.v1", "authority_effect": "None",
        "source_commit": commit, "source_tree": inventory["source_tree"],
        "host": platform.platform(), "python": sys.version,
        "python_executable": sys.executable,
        "runner_context_before": runner_before,
        "native_build_provenance": "REQUIRES_SEPARATE_EXACT_SOURCE_BUILD_RECEIPT",
        "nonclaims": ["behavioral execution", "operational enforcement", "ownership approval",
                      "live providers", "Linux portability", "campaign completion"],
        "native_binary": {"path": str(native.resolve()), "sha256": expected_digest},
        "command": [str(native.resolve())], "started_utc": started, "finished_utc": finished,
        "exit_code": exit_code, "producer_failure": producer_failure, "input_sha256": sha256(raw_input),
        "stdout_sha256": sha256(stdout), "stderr_sha256": sha256(stderr),
        "status": "INTEGRITY_REFUSED",
    }
    _classify_native_receipt(
        receipt, inventory, raw_input, stdout, exit_code, producer_failure
    )
    _guard_native_integrity(receipt, native, expected_digest, root, runner_before)
    (output / "receipt.json").write_bytes(canonical_bytes(receipt) + b"\n")
    print(json.dumps({"status": receipt["status"], "receipt": str(output / "receipt.json"), "counts": inventory["counts"]}))
    return {"STATIC_COMPLETE": 0, "STATIC_INCOMPLETE": 1, "INTEGRITY_REFUSED": 2}[receipt["status"]]


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--commit", required=True)
    parser.add_argument("--bindings", default=DEFAULT_BINDINGS)
    parser.add_argument("--native", required=True, type=Path)
    parser.add_argument("--native-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        return run(args.root.resolve(), args.commit, args.bindings, args.native, args.native_sha256, args.output)
    except (BindingAuditError, git_objects.CensusError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        print(json.dumps({"status": "REFUSED", "error": str(error), "authority_effect": "None"}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
