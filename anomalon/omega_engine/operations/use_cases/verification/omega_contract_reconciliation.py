"""Inventory the two Omega contract corpora from one exact Git commit.

This module produces an M1 reconciliation *decision queue*.  It reads tree and
blob objects without importing or executing either contract corpus.  A clean
inventory proves only that the recorded bytes match the requested Git commit;
it does not validate contract behavior, choose a conflicting definition,
authorize a migration, or implement an ``omega.contract.v2`` to v1 projection.

``AuthorityEffect: None``.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable, Mapping, Sequence

try:
    import yaml
except ImportError:  # pragma: no cover - the CLI reports the named refusal.
    yaml = None  # type: ignore[assignment]

from anomalon.omega_engine.operations.use_cases.verification import (
    symbol_game_attack_surface as _git_objects,
)
from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface import (
    CensusError,
)

SCHEMA = "omega.contract.reconciliation.inventory.v1"
GENERATOR_VERSION = "1.0.0"
AUTHORITY_EFFECT = "None"
MANIFEST_SEMANTICS = (
    "Pinned Git-object inventory and open reconciliation decision queue only; "
    "no behavioral validation, authority selection, corpus rewrite, migration "
    "approval, or omega.contract.v2-to-v1 conversion."
)

GOVERNANCE_PREFIX = "omega_engine_governance/contracts"
RUST_LOCAL_PREFIX = (
    "omega_engine_governance/contracts/contract_canonical_definitions"
)
CORPORA: tuple[tuple[str, str], ...] = (
    ("governance", GOVERNANCE_PREFIX),
    ("rust_local", RUST_LOCAL_PREFIX),
)

SUPPORTED_SCHEMAS: Mapping[str, str] = {
    "omega.contract.v1": "SUPPORTED_OMEGA_CONTRACT_V1",
    "omega.contract.v2": "SUPPORTED_OMEGA_CONTRACT_V2",
    "omega.file_contract.v1": "SUPPORTED_OMEGA_FILE_CONTRACT_V1",
}
IDENTITY_FIELDS = ("contract_id", "packet_id", "example_id", "document_id")
MAX_YAML_BYTES = 4 * 1024 * 1024

_HEX_OBJECT = re.compile(r"^(?:[0-9a-f]{40}|[0-9a-f]{64})$")
_HEX64 = re.compile(r"^[0-9a-f]{64}$")


class _DuplicateYamlKey(ValueError):
    """An explicit YAML mapping key appeared more than once."""


if yaml is not None:

    class _UniqueKeySafeLoader(yaml.SafeLoader):
        pass


    def _construct_unique_mapping(
        loader: Any, node: Any, deep: bool = False
    ) -> Mapping[Any, Any]:
        # Check the authored mapping before flattening YAML merge keys.  An
        # explicit override of a merged mapping is legal; two explicit keys in
        # the same mapping are not.
        seen: set[Any] = set()
        for key_node, _ in node.value:
            if key_node.tag == "tag:yaml.org,2002:merge":
                continue
            key = loader.construct_object(key_node, deep=deep)
            try:
                duplicate = key in seen
                seen.add(key)
            except TypeError as exc:
                raise yaml.constructor.ConstructorError(
                    "while constructing a mapping",
                    node.start_mark,
                    "found an unhashable key",
                    key_node.start_mark,
                ) from exc
            if duplicate:
                line = key_node.start_mark.line + 1
                raise _DuplicateYamlKey(
                    f"duplicate explicit mapping key {key!r} at line {line}"
                )
        loader.flatten_mapping(node)
        return yaml.SafeLoader.construct_mapping(loader, node, deep=deep)


    _UniqueKeySafeLoader.add_constructor(
        yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,
        _construct_unique_mapping,
    )
else:  # pragma: no cover - use is guarded by the named dependency refusal.
    _UniqueKeySafeLoader = None  # type: ignore[assignment,misc]


@dataclass(frozen=True, slots=True)
class ReconciliationInventory:
    """Header, path records, and contract-identity comparison records."""

    header: Mapping[str, Any]
    documents: tuple[Mapping[str, Any], ...]
    identities: tuple[Mapping[str, Any], ...]


def _ordered(values: Iterable[str]) -> list[str]:
    return sorted(values, key=lambda value: value.encode("utf-8"))


def _is_under(path: str, prefix: str) -> bool:
    return path == prefix or path.startswith(prefix + "/")


def _corpus_for(path: str) -> str | None:
    for corpus, prefix in CORPORA:
        if _is_under(path, prefix):
            return corpus
    return None


def _error(code: str, detail: str) -> dict[str, str]:
    return {"code": code, "detail": detail}


def _canonical_errors(errors: Iterable[Mapping[str, str]]) -> list[dict[str, str]]:
    unique = {(str(error["code"]), str(error["detail"])) for error in errors}
    return [
        {"code": code, "detail": detail}
        for code, detail in sorted(unique, key=lambda row: (row[0], row[1]))
    ]


def _identity_from(document: Mapping[str, Any]) -> tuple[str | None, str | None]:
    for field in IDENTITY_FIELDS:
        if field not in document:
            continue
        value = document[field]
        if isinstance(value, str) and value.strip():
            return field, value
        return field, None
    return None, None


def _load_contract_yaml(
    raw: bytes,
) -> tuple[Mapping[str, Any] | None, list[dict[str, str]]]:
    errors: list[dict[str, str]] = []
    if len(raw) > MAX_YAML_BYTES:
        errors.append(
            _error(
                "YAML_SIZE_LIMIT_EXCEEDED",
                f"{len(raw)} bytes exceeds the {MAX_YAML_BYTES}-byte parse ceiling",
            )
        )
        return None, errors
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        errors.append(_error("YAML_UTF8_INVALID", f"invalid UTF-8 at byte {exc.start}"))
        return None, errors
    if yaml is None:
        raise CensusError("PyYAML is required for contract reconciliation")
    try:
        loaded = yaml.load(text, Loader=_UniqueKeySafeLoader)
    except _DuplicateYamlKey as exc:
        errors.append(_error("YAML_DUPLICATE_KEY", str(exc)))
        return None, errors
    except yaml.YAMLError as exc:
        problem = getattr(exc, "problem", None) or type(exc).__name__
        errors.append(_error("YAML_PARSE_FAILED", str(problem)))
        return None, errors
    if not isinstance(loaded, Mapping):
        errors.append(_error("YAML_ROOT_NOT_MAPPING", "YAML root must be a mapping"))
        return None, errors
    return loaded, errors


def _classify_schema(
    parsed: Mapping[str, Any], errors: list[dict[str, str]]
) -> tuple[str | None, str]:
    raw_schema = parsed.get("schema_version")
    if raw_schema is None or raw_schema == "":
        errors.append(_error("SCHEMA_VERSION_MISSING", "schema_version is absent or empty"))
        return None, "MISSING_SCHEMA_REVIEW_REQUIRED"
    if type(raw_schema) is not str:
        errors.append(
            _error(
                "SCHEMA_VERSION_INVALID",
                f"schema_version must be a string, got {type(raw_schema).__name__}",
            )
        )
        return None, "INVALID_SCHEMA_REVIEW_REQUIRED"
    classification = SUPPORTED_SCHEMAS.get(raw_schema, "UNSUPPORTED_SCHEMA_REVIEW_REQUIRED")
    if raw_schema not in SUPPORTED_SCHEMAS:
        errors.append(
            _error(
                "SCHEMA_VERSION_UNSUPPORTED",
                f"unsupported schema_version {raw_schema!r}",
            )
        )
    return raw_schema, classification


def _apply_identity_checks(
    parsed: Mapping[str, Any],
    path: str,
    errors: list[dict[str, str]],
    schema_version: str | None,
) -> tuple[str | None, str | None, str | None]:
    identity_field, identity = _identity_from(parsed)
    if identity_field is not None and identity is None:
        errors.append(
            _error(
                "DOCUMENT_IDENTITY_INVALID",
                f"{identity_field} must be a nonempty string",
            )
        )
    contract_id = None
    raw_contract_id = parsed.get("contract_id")
    if isinstance(raw_contract_id, str) and raw_contract_id.strip():
        contract_id = raw_contract_id
    elif "contract_id" in parsed:
        errors.append(
            _error("CONTRACT_ID_INVALID", "contract_id must be a nonempty string")
        )
    supported = schema_version in SUPPORTED_SCHEMAS
    operational_name = path.endswith(".contract.yaml")
    if supported and contract_id is None:
        errors.append(
            _error(
                "CONTRACT_ID_MISSING",
                "a supported contract schema requires contract_id",
            )
        )
    if operational_name and contract_id is None:
        errors.append(
            _error(
                "OPERATIONAL_CONTRACT_ID_MISSING",
                "*.contract.yaml requires a nonempty contract_id",
            )
        )
    if supported and not operational_name:
        errors.append(
            _error(
                "CONTRACT_FILENAME_NONCANONICAL",
                "supported contract schema is not named *.contract.yaml",
            )
        )
    return identity_field, identity, contract_id


def _document_review_state(
    schema_classification: str, errors: list[dict[str, str]]
) -> str:
    if schema_classification in {
        "MISSING_SCHEMA_REVIEW_REQUIRED",
        "INVALID_SCHEMA_REVIEW_REQUIRED",
        "UNSUPPORTED_SCHEMA_REVIEW_REQUIRED",
    }:
        return "REFERENCE_REVIEW_REQUIRED_NOT_VALIDATED"
    if errors:
        return "SCHEMA_RECOGNIZED_ENVELOPE_REFUSED"
    return "SCHEMA_RECOGNIZED_SEMANTIC_REVIEW_OPEN"


def _document_record(
    *,
    path: str,
    corpus: str,
    mode: str,
    blob_oid: str,
    declared_size: int | None,
    raw: bytes,
) -> dict[str, Any]:
    parsed, errors = _load_contract_yaml(raw)
    schema_version: str | None = None
    identity_field: str | None = None
    identity: str | None = None
    contract_id: str | None = None
    if parsed is None:
        schema_classification = "UNPARSEABLE_YAML"
        review_state = "PARSE_REFUSED"
    else:
        schema_version, schema_classification = _classify_schema(parsed, errors)
        identity_field, identity, contract_id = _apply_identity_checks(
            parsed, path, errors, schema_version
        )
        review_state = _document_review_state(schema_classification, errors)

    canonical_errors = _canonical_errors(errors)
    return {
        "path": path,
        "corpus": corpus,
        "mode": mode,
        "blob_oid": blob_oid,
        "declared_byte_count": declared_size,
        "byte_count": len(raw),
        "raw_sha256": hashlib.sha256(raw).hexdigest(),
        "operational_filename": path.endswith(".contract.yaml"),
        "identity_field": identity_field,
        "identity": identity,
        "contract_id": contract_id,
        "schema_version": schema_version,
        "schema_classification": schema_classification,
        "review_state": review_state,
        "validated_reference": False,
        "behavioral_validation": "NOT_PERFORMED",
        "errors": canonical_errors,
    }


def _identity_records(
    documents: Sequence[Mapping[str, Any]],
) -> tuple[Mapping[str, Any], ...]:
    by_id: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
    for document in documents:
        contract_id = document.get("contract_id")
        if isinstance(contract_id, str) and contract_id:
            by_id[contract_id].append(document)

    records: list[Mapping[str, Any]] = []
    for contract_id in _ordered(by_id):
        claimed = sorted(
            by_id[contract_id], key=lambda row: row["path"].encode("utf-8")
        )
        corpora = _ordered({str(row["corpus"]) for row in claimed})
        digests = _ordered({str(row["raw_sha256"]) for row in claimed})
        schemas = _ordered(
            {
                str(row["schema_version"])
                for row in claimed
                if row.get("schema_version") is not None
            }
        )
        if len(claimed) == 1:
            comparison = "SINGLE_LOCATION"
        elif len(digests) == 1:
            comparison = "BYTE_IDENTICAL_DUPLICATE"
        else:
            comparison = "BYTE_DIFFERENT_RECONCILIATION_REQUIRED"

        if comparison == "BYTE_DIFFERENT_RECONCILIATION_REQUIRED":
            decision_state = "OPEN_BYTE_DIFFERENCE_RECONCILIATION"
        elif comparison == "BYTE_IDENTICAL_DUPLICATE":
            decision_state = "OPEN_DEDUPLICATION_REVIEW"
        elif corpora == ["rust_local"]:
            decision_state = "OPEN_GOVERNANCE_IMPORT_REVIEW"
        else:
            decision_state = "RECORDED_GOVERNANCE_ONLY"

        authority_precedence = (
            "GOVERNANCE_FAVORED_REVIEW_REQUIRED"
            if "governance" in corpora
            else "RUST_LOCAL_ONLY_IMPORT_REVIEW_REQUIRED"
        )
        v2_projection = (
            "REFUSED_NO_V2_TO_V1_POLICY"
            if "omega.contract.v2" in schemas
            else "NOT_APPLICABLE"
        )
        locations = [
            {
                "path": row["path"],
                "corpus": row["corpus"],
                "blob_oid": row["blob_oid"],
                "raw_sha256": row["raw_sha256"],
                "schema_version": row["schema_version"],
                "schema_classification": row["schema_classification"],
                "review_state": row["review_state"],
            }
            for row in claimed
        ]
        records.append(
            {
                "contract_id": contract_id,
                "comparison": comparison,
                "comparison_basis": "EXACT_RAW_BLOB_BYTES",
                "corpora": corpora,
                "schemas": schemas,
                "raw_sha256s": digests,
                "locations": locations,
                "authority_precedence": authority_precedence,
                "selected_location": None,
                "automatic_action": "NONE",
                "decision_state": decision_state,
                "v2_to_v1_projection": v2_projection,
            }
        )
    return tuple(records)


def _counts(
    documents: Sequence[Mapping[str, Any]],
    identities: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    corpus_counts = Counter(str(row["corpus"]) for row in documents)
    schema_counts = Counter(str(row["schema_classification"]) for row in documents)
    error_counts = Counter(
        str(error["code"]) for row in documents for error in row["errors"]
    )
    comparison_counts = Counter(str(row["comparison"]) for row in identities)
    decision_counts = Counter(str(row["decision_state"]) for row in identities)
    return {
        "yaml_documents": len(documents),
        "contract_identities": len(identities),
        "documents_with_named_errors": sum(bool(row["errors"]) for row in documents),
        "corpus_documents": dict(sorted(corpus_counts.items())),
        "schema_classifications": dict(sorted(schema_counts.items())),
        "error_codes": dict(sorted(error_counts.items())),
        "identity_comparisons": dict(sorted(comparison_counts.items())),
        "decision_states": dict(sorted(decision_counts.items())),
        "shared_contract_identities": sum(
            row["corpora"] == ["governance", "rust_local"] for row in identities
        ),
        "governance_only_contract_identities": sum(
            row["corpora"] == ["governance"] for row in identities
        ),
        "rust_local_only_contract_identities": sum(
            row["corpora"] == ["rust_local"] for row in identities
        ),
        "open_identity_decisions": sum(
            str(row["decision_state"]).startswith("OPEN_") for row in identities
        ),
    }


def _findings(
    documents: Sequence[Mapping[str, Any]],
    identities: Sequence[Mapping[str, Any]],
) -> list[dict[str, Any]]:
    affected = {
        "BYTE_IDENTICAL_DUPLICATES_REQUIRE_DEDUPLICATION_REVIEW": sum(
            row["comparison"] == "BYTE_IDENTICAL_DUPLICATE" for row in identities
        ),
        "BYTE_DIFFERENT_IDENTITIES_REQUIRE_RECONCILIATION": sum(
            row["comparison"] == "BYTE_DIFFERENT_RECONCILIATION_REQUIRED"
            for row in identities
        ),
        "RUST_LOCAL_IDENTITIES_REQUIRE_GOVERNANCE_IMPORT_REVIEW": sum(
            row["corpora"] == ["rust_local"] for row in identities
        ),
        "V2_TO_V1_CONVERSION_NOT_IMPLEMENTED": sum(
            row["schema_version"] == "omega.contract.v2" for row in documents
        ),
        "UNCLASSIFIED_YAML_REQUIRES_REFERENCE_REVIEW": sum(
            row["review_state"] == "REFERENCE_REVIEW_REQUIRED_NOT_VALIDATED"
            for row in documents
        ),
        "NAMED_PARSE_OR_SCHEMA_ERRORS_RECORDED": sum(
            bool(row["errors"]) for row in documents
        ),
    }
    details = {
        "BYTE_IDENTICAL_DUPLICATES_REQUIRE_DEDUPLICATION_REVIEW": (
            "Equal bytes do not authorize deleting either location."
        ),
        "BYTE_DIFFERENT_IDENTITIES_REQUIRE_RECONCILIATION": (
            "One contract_id names nonidentical bytes; governance is favored but no "
            "winner was selected."
        ),
        "RUST_LOCAL_IDENTITIES_REQUIRE_GOVERNANCE_IMPORT_REVIEW": (
            "Rust-local-only identities were recorded, not copied or promoted."
        ),
        "V2_TO_V1_CONVERSION_NOT_IMPLEMENTED": (
            "Recognizing the v2 schema is not a v1 runtime projection."
        ),
        "UNCLASSIFIED_YAML_REQUIRES_REFERENCE_REVIEW": (
            "Unknown or missing schemas are not silently accepted as references."
        ),
        "NAMED_PARSE_OR_SCHEMA_ERRORS_RECORDED": (
            "Inventory integrity can pass while corpus conformance remains open."
        ),
    }
    return [
        {
            "finding_id": finding_id,
            "state": "OPEN",
            "affected_count": affected[finding_id],
            "detail": details[finding_id],
        }
        for finding_id in sorted(affected)
        if affected[finding_id]
    ]


def build_inventory(root: Path, revision: str) -> ReconciliationInventory:
    """Build the deterministic inventory from committed tree/blob objects only."""

    root = root.resolve()
    commit = _git_objects.resolve_commit(root, revision)
    entries = _git_objects._tree_entries(root, commit)
    selected = [
        path
        for path in _ordered(entries)
        if _corpus_for(path) is not None
        and path.lower().endswith((".yaml", ".yml"))
    ]
    corpus_path_counts = Counter(_corpus_for(path) for path in selected)
    missing = [corpus for corpus, _ in CORPORA if not corpus_path_counts[corpus]]
    if missing:
        raise CensusError(
            "contract reconciliation found zero YAML files for: " + ", ".join(missing)
        )

    documents: list[Mapping[str, Any]] = []
    with _git_objects._BatchBlobReader(root) as reader:
        for path in selected:
            entry = entries[path]
            if entry.object_type != "blob":
                raise CensusError(f"contract YAML is not a Git blob: {path}")
            raw = reader.read(entry.oid)
            if entry.byte_count is not None and entry.byte_count != len(raw):
                raise CensusError(
                    f"Git tree size disagrees with contract blob bytes: {path}"
                )
            corpus = _corpus_for(path)
            if corpus is None:  # selected above; protects type narrowing.
                raise CensusError(f"contract YAML escaped both corpora: {path}")
            documents.append(
                _document_record(
                    path=path,
                    corpus=corpus,
                    mode=entry.mode,
                    blob_oid=entry.oid,
                    declared_size=entry.byte_count,
                    raw=raw,
                )
            )

    identity_records = _identity_records(documents)
    header = {
        "schema": SCHEMA,
        "generator_version": GENERATOR_VERSION,
        "authority_effect": AUTHORITY_EFFECT,
        "manifest_semantics": MANIFEST_SEMANTICS,
        "baseline_commit": commit,
        "baseline_tree": _git_objects._tree_sha(root, commit),
        "corpus_prefixes": {name: prefix for name, prefix in CORPORA},
        "governance_precedence": (
            "GOVERNANCE_FAVORED_FOR_REVIEW; NO AUTOMATIC WINNER OR WRITE"
        ),
        "behavioral_validation": "NOT_PERFORMED",
        "migration_state": "DECISION_QUEUE_ONLY",
        "v2_to_v1_projection": "NOT_IMPLEMENTED",
        "comparison_nonclaim": (
            "Nonidentical raw bytes require semantic review; byte inequality alone "
            "does not prove semantic incompatibility."
        ),
        "counts": _counts(documents, identity_records),
        "findings": _findings(documents, identity_records),
    }
    inventory = ReconciliationInventory(
        header=header,
        documents=tuple(documents),
        identities=identity_records,
    )
    validate_inventory(inventory)
    return inventory


def _validate_reconciliation_header(header: Mapping[str, Any]) -> None:
    required = {
        "schema": SCHEMA,
        "generator_version": GENERATOR_VERSION,
        "authority_effect": AUTHORITY_EFFECT,
        "manifest_semantics": MANIFEST_SEMANTICS,
        "governance_precedence": (
            "GOVERNANCE_FAVORED_FOR_REVIEW; NO AUTOMATIC WINNER OR WRITE"
        ),
        "behavioral_validation": "NOT_PERFORMED",
        "migration_state": "DECISION_QUEUE_ONLY",
        "v2_to_v1_projection": "NOT_IMPLEMENTED",
    }
    for key, expected in required.items():
        if header.get(key) != expected:
            raise CensusError(f"contract reconciliation {key} is invalid")
    if _HEX_OBJECT.fullmatch(str(header.get("baseline_commit", ""))) is None:
        raise CensusError("contract reconciliation baseline commit is invalid")
    if _HEX_OBJECT.fullmatch(str(header.get("baseline_tree", ""))) is None:
        raise CensusError("contract reconciliation baseline tree is invalid")
    if header.get("corpus_prefixes") != {name: prefix for name, prefix in CORPORA}:
        raise CensusError("contract reconciliation corpus prefixes are invalid")


def _validate_document_paths(documents: Sequence[Mapping[str, Any]]) -> None:
    paths = [row.get("path") for row in documents]
    if any(type(path) is not str or not path for path in paths):
        raise CensusError("contract reconciliation document path is invalid")
    if paths != _ordered(set(paths)):
        raise CensusError(
            "contract reconciliation paths must be unique and UTF-8 byte sorted"
        )


def _validate_document_bytes(row: Mapping[str, Any], path: str) -> None:
    corpus = _corpus_for(path)
    if corpus is None or row.get("corpus") != corpus:
        raise CensusError(f"contract reconciliation corpus is invalid for {path}")
    if not path.lower().endswith((".yaml", ".yml")):
        raise CensusError(f"contract reconciliation contains non-YAML path: {path}")
    if _HEX_OBJECT.fullmatch(str(row.get("blob_oid", ""))) is None:
        raise CensusError(f"contract reconciliation blob OID is invalid: {path}")
    if _HEX64.fullmatch(str(row.get("raw_sha256", ""))) is None:
        raise CensusError(f"contract reconciliation raw SHA-256 is invalid: {path}")
    if type(row.get("byte_count")) is not int or row["byte_count"] < 0:
        raise CensusError(f"contract reconciliation byte count is invalid: {path}")
    if row.get("declared_byte_count") != row["byte_count"]:
        raise CensusError(f"contract reconciliation Git size is invalid: {path}")


def _validate_document_review(row: Mapping[str, Any], path: str) -> None:
    allowed_schema_classes = {
        *SUPPORTED_SCHEMAS.values(),
        "MISSING_SCHEMA_REVIEW_REQUIRED",
        "INVALID_SCHEMA_REVIEW_REQUIRED",
        "UNSUPPORTED_SCHEMA_REVIEW_REQUIRED",
        "UNPARSEABLE_YAML",
    }
    allowed_review_states = {
        "PARSE_REFUSED",
        "REFERENCE_REVIEW_REQUIRED_NOT_VALIDATED",
        "SCHEMA_RECOGNIZED_ENVELOPE_REFUSED",
        "SCHEMA_RECOGNIZED_SEMANTIC_REVIEW_OPEN",
    }
    if row.get("schema_classification") not in allowed_schema_classes:
        raise CensusError(f"contract reconciliation schema class is invalid: {path}")
    if row.get("review_state") not in allowed_review_states:
        raise CensusError(f"contract reconciliation review state is invalid: {path}")
    if bool(row.get("validated_reference")):
        raise CensusError(f"contract reconciliation promoted a reference: {path}")
    if row.get("behavioral_validation") != "NOT_PERFORMED":
        raise CensusError(f"contract reconciliation claimed validation: {path}")
    errors = row.get("errors")
    if not isinstance(errors, list) or errors != _canonical_errors(errors):
        raise CensusError(f"contract reconciliation errors are invalid: {path}")


def _validate_documents(documents: Sequence[Mapping[str, Any]]) -> None:
    _validate_document_paths(documents)
    for row in documents:
        path = row["path"]
        _validate_document_bytes(row, path)
        _validate_document_review(row, path)


def validate_inventory(inventory: ReconciliationInventory) -> None:
    """Validate structure and recompute every summary/identity comparison."""

    header = inventory.header
    _validate_reconciliation_header(header)
    _validate_documents(inventory.documents)
    expected_identities = _identity_records(inventory.documents)
    if inventory.identities != expected_identities:
        raise CensusError("contract reconciliation identity comparisons disagree")
    if header.get("counts") != _counts(inventory.documents, inventory.identities):
        raise CensusError("contract reconciliation counts disagree")
    if header.get("findings") != _findings(
        inventory.documents, inventory.identities
    ):
        raise CensusError("contract reconciliation findings disagree")


def render_inventory(inventory: ReconciliationInventory) -> bytes:
    validate_inventory(inventory)
    payload = {
        "header": inventory.header,
        "documents": list(inventory.documents),
        "identities": list(inventory.identities),
    }
    return (
        json.dumps(
            payload,
            ensure_ascii=False,
            sort_keys=True,
            separators=(",", ":"),
        )
        + "\n"
    ).encode("utf-8")


def _unique_json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    value: dict[str, Any] = {}
    for key, child in pairs:
        if key in value:
            raise CensusError(f"contract inventory contains duplicate JSON key: {key}")
        value[key] = child
    return value


def _load_bytes(data: bytes) -> ReconciliationInventory:
    if data.startswith(b"\xef\xbb\xbf"):
        raise CensusError("contract inventory must be UTF-8 without BOM")
    try:
        payload = json.loads(
            data.decode("utf-8"), object_pairs_hook=_unique_json_object
        )
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise CensusError("contract inventory is invalid JSON") from exc
    if type(payload) is not dict:
        raise CensusError("contract inventory JSON root must be an object")
    if set(payload) != {"header", "documents", "identities"}:
        raise CensusError("contract inventory JSON sections are invalid")
    if type(payload["header"]) is not dict:
        raise CensusError("contract inventory header is invalid")
    if type(payload["documents"]) is not list or any(
        type(row) is not dict for row in payload["documents"]
    ):
        raise CensusError("contract inventory documents are invalid")
    if type(payload["identities"]) is not list or any(
        type(row) is not dict for row in payload["identities"]
    ):
        raise CensusError("contract inventory identities are invalid")
    inventory = ReconciliationInventory(
        payload["header"], tuple(payload["documents"]), tuple(payload["identities"])
    )
    try:
        validate_inventory(inventory)
    except (KeyError, TypeError, ValueError) as exc:
        raise CensusError("contract inventory metadata has invalid types") from exc
    return inventory


def load_inventory(path: Path) -> ReconciliationInventory:
    if not path.is_file():
        raise CensusError(f"contract reconciliation inventory is missing: {path}")
    return _load_bytes(path.read_bytes())


def _destination(root: Path, path: Path) -> Path:
    destination = path if path.is_absolute() else root / path
    destination = destination.resolve()
    if destination.suffix.lower() != ".json":
        raise CensusError("contract reconciliation output must be a .json file")
    for _, prefix in CORPORA:
        corpus_root = (root / prefix).resolve()
        try:
            destination.relative_to(corpus_root)
        except ValueError:
            continue
        raise CensusError("contract reconciliation refuses to write inside a corpus")
    return destination


def write_inventory(
    root: Path, revision: str, path: Path
) -> ReconciliationInventory:
    inventory = build_inventory(root, revision)
    destination = _destination(root.resolve(), path)
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(render_inventory(inventory))
    return inventory


def check_inventory(
    root: Path, revision: str, path: Path
) -> ReconciliationInventory:
    """Rebuild against the caller-supplied baseline and compare exact JSON bytes."""

    root = root.resolve()
    expected_commit = _git_objects.resolve_commit(root, revision)
    destination = _destination(root, path)
    if not destination.is_file():
        raise CensusError(
            f"contract reconciliation inventory is missing: {destination}"
        )
    shipped_bytes = destination.read_bytes()
    shipped = _load_bytes(shipped_bytes)
    expected_tree = _git_objects._tree_sha(root, expected_commit)
    if (
        shipped.header["baseline_commit"] != expected_commit
        or shipped.header["baseline_tree"] != expected_tree
    ):
        raise CensusError(
            "contract reconciliation inventory has a stale baseline; expected "
            + expected_commit
        )
    rebuilt = build_inventory(root, expected_commit)
    if shipped_bytes != render_inventory(rebuilt):
        raise CensusError(
            "contract reconciliation inventory is stale or non-canonical"
        )
    return rebuilt


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("generate", "check"))
    parser.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[3]
    )
    parser.add_argument(
        "--baseline",
        required=True,
        help="Expected Git commit; required independently for generate and check",
    )
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        operation = write_inventory if args.action == "generate" else check_inventory
        inventory = operation(args.root.resolve(), args.baseline, args.output)
    except (CensusError, OSError) as exc:
        print(
            json.dumps(
                {
                    "integrity": "REFUSED",
                    "error": str(exc),
                    "authority_effect": AUTHORITY_EFFECT,
                },
                sort_keys=True,
            ),
            file=sys.stderr,
        )
        return 2
    print(
        json.dumps(
            {
                "integrity": "PASS",
                "baseline_commit": inventory.header["baseline_commit"],
                "baseline_tree": inventory.header["baseline_tree"],
                "counts": inventory.header["counts"],
                "reconciliation_decisions": "OPEN",
                "migration": "NOT_APPLIED",
                "v2_to_v1_projection": "NOT_IMPLEMENTED",
                "authority_effect": AUTHORITY_EFFECT,
                "nonclaim": MANIFEST_SEMANTICS,
            },
            sort_keys=True,
        )
    )
    return 0


__all__ = [
    "AUTHORITY_EFFECT",
    "CORPORA",
    "GENERATOR_VERSION",
    "GOVERNANCE_PREFIX",
    "MANIFEST_SEMANTICS",
    "RUST_LOCAL_PREFIX",
    "ReconciliationInventory",
    "SCHEMA",
    "SUPPORTED_SCHEMAS",
    "build_inventory",
    "check_inventory",
    "load_inventory",
    "main",
    "render_inventory",
    "validate_inventory",
    "write_inventory",
]


if __name__ == "__main__":
    raise SystemExit(main())
