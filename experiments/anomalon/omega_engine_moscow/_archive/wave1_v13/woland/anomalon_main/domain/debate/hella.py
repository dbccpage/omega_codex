"""Hella Debate Role: Cold Gate & Epistemic Immune Epitope Screening.

YAML specifications supply nonblocking diagnostics. A composition-injected checker
may veto exact candidate bytes; caller danger flags cannot activate learned guards.
The OEEIS checker wrapper separately verifies admission and independent host health.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import yaml

from omega_engine_epistemic_immune_system.domain.safe_pattern import (
    UnsafePatternRefusal,
    compile_safe_pattern,
)
from omega_engine_epistemic_immune_system.domain.thymus import ThymusGate
from omega_engine_epistemic_immune_system.domain.value_objects import DetectorRule
from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.evidence import (
    CandidateCheckV1,
    CheckerVerdict,
    CritiqueStatus,
    StructuredCritiqueV1,
    sha256_ref,
)
from omega_engine_woland.domain.native import (
    NativeOperationPort,
    get_native_support_port,
    invoke as invoke_native_support,
)
from omega_engine_woland.domain.ports import (
    CandidateCheckerPort,
    SourceFileReaderPort,
    get_source_file_reader_port,
)

PINNED_DERIVATION_DAG_SHA256 = (
    "ad9b0b08a0c6b45d9cd47a03ab0bfe4577712a1827e242fbb05373707484a640"
)
FACTOR_WITNESS_TAG = "omega.woland.factor-witness.v1"
PARITY_SOLUTION_TAG = "omega.woland.parity-solution-witness.v1"
CONJUNCTION_WITNESS_TAG = "omega.woland.descent-conjunction-witness.v1"
ABSTENTION_RECEIPT_TAG = "omega.woland.abstention-receipt.v1"
REPAIR_PROGRESS_TAG = "omega.woland.obstruction-repair-progress.v1"
REPORT_DESCENT_INPUT_TAG = "omega.woland.report-descent-input.v1"
PARITY_SYSTEM_INPUT_TAG = "omega.woland.parity-system-input.v1"
ALLOWED_CHANNEL_TAG = "omega.woland.allowed-channel.v1"
REQUEST_COMMITMENT_TAG = "omega.woland.descent-request-commitment.v1"
SEMANTIC_TASK_INPUT_TAG = "omega.woland.semantic-task-input.v1"
UNPARSED_REQUEST_SHA256 = "0" * 64
_BUCKETS = frozenset({"DERIVED", "OWED", "IMAGINED"})

_MAX_STRICT_JCS_BYTES = 4 * 1024 * 1024
_MAX_STRICT_JCS_DEPTH = 64
_MAX_STRICT_JCS_NODES = 65_536
_CANONICAL_NONNEG_DECIMAL = re.compile(r"^(?:0|[1-9][0-9]*)$")
_LOWERCASE_SHA256_HEX = re.compile(r"^[0-9a-f]{64}$")


def is_canonical_nonneg_decimal(text: str) -> bool:
    """True iff `text` is a canonical nonnegative integer string `0|[1-9][0-9]*`."""
    return type(text) is str and _CANONICAL_NONNEG_DECIMAL.fullmatch(text) is not None


def _ensure_no_surrogates(text: str) -> None:
    try:
        text.encode("utf-8", errors="strict")
    except UnicodeEncodeError as exc:
        raise ValueError("JCS_UNPAIRED_SURROGATE: unpaired UTF-16 surrogate") from exc


def parse_strict_jcs_bytes(raw: bytes) -> Any:
    """Parse a number-free JSON tree from bounded UTF-8 input.

    Leaves may be strings, booleans or null. Numeric fields travel as decimal
    strings. Parsing rejects a BOM, malformed UTF-8, unpaired UTF-16 surrogates,
    JSON number tokens and duplicate keys after escape decoding.
    """
    if type(raw) is not bytes:
        raise TypeError("JCS_INVALID_UTF8: input must be exact bytes")
    if len(raw) > _MAX_STRICT_JCS_BYTES:
        raise ValueError("JCS_INPUT_TOO_LARGE: payload exceeds 4 MiB ceiling")
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError("JCS_UTF8_BOM_FORBIDDEN: UTF-8 BOM is forbidden")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError("JCS_INVALID_UTF8: input is not valid UTF-8") from exc

    def _reject_number(token: str) -> Any:
        raise ValueError(f"JCS_NUMBER_TOKEN_FORBIDDEN: JSON number token forbidden: {token}")

    def _unique_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, val in pairs:
            _ensure_no_surrogates(key)
            if key in result:
                raise ValueError(f"JCS_DUPLICATE_KEY: duplicate object key {key!r}")
            result[key] = val
        return result

    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_unique_pairs,
            parse_int=_reject_number,
            parse_float=_reject_number,
            parse_constant=_reject_number,
        )
    except json.JSONDecodeError as exc:
        raise ValueError(f"JCS_SYNTAX_ERROR: {exc}") from exc
    except ValueError:
        raise
    except Exception as exc:  # pragma: no cover - defensive syntax conversion
        raise ValueError(f"JCS_SYNTAX_ERROR: {exc}") from exc

    nodes = 0

    def _validate(val: Any, depth: int) -> None:
        nonlocal nodes
        nodes += 1
        if nodes > _MAX_STRICT_JCS_NODES:
            raise ValueError("JCS_NODE_LIMIT_EXCEEDED: node limit exceeded")
        if val is None or type(val) is bool:
            return
        if type(val) is str:
            _ensure_no_surrogates(val)
            return
        if type(val) is list:
            if depth + 1 > _MAX_STRICT_JCS_DEPTH:
                raise ValueError("JCS_DEPTH_LIMIT_EXCEEDED: depth limit exceeded")
            for item in val:
                _validate(item, depth + 1)
            return
        if type(val) is dict:
            if depth + 1 > _MAX_STRICT_JCS_DEPTH:
                raise ValueError("JCS_DEPTH_LIMIT_EXCEEDED: depth limit exceeded")
            for key, item in val.items():
                if type(key) is not str:
                    raise ValueError("JCS_SYNTAX_ERROR: object keys must be strings")
                _ensure_no_surrogates(key)
                _validate(item, depth + 1)
            return
        raise ValueError(
            f"JCS_NUMBER_TOKEN_FORBIDDEN: unsupported token type {type(val).__name__}"
        )

    _validate(parsed, 0)
    return parsed


def _append_quoted_json_string(value: str, parts: list[str]) -> None:
    _ensure_no_surrogates(value)
    parts.append('"')
    for ch in value:
        code = ord(ch)
        if ch == '"':
            parts.append('\\"')
        elif ch == "\\":
            parts.append("\\\\")
        elif code == 0x08:
            parts.append("\\b")
        elif code == 0x0C:
            parts.append("\\f")
        elif ch == "\n":
            parts.append("\\n")
        elif ch == "\r":
            parts.append("\\r")
        elif ch == "\t":
            parts.append("\\t")
        elif code < 0x20:
            parts.append(f"\\u{code:04x}")
        else:
            parts.append(ch)
    parts.append('"')


def canonical_jcs_bytes(value: Any) -> bytes:
    """Serialize a number-free JSON tree to compact UTF-8 bytes.

    Object keys are ordered by UTF-16 code units. Arrays retain their order.
    Strings, booleans and null are the permitted leaves. The descent schema
    carries its integer fields as decimal strings.
    """
    parts: list[str] = []

    def _emit(item: Any) -> None:
        if item is None:
            parts.append("null")
        elif type(item) is bool:
            parts.append("true" if item else "false")
        elif type(item) is str:
            _append_quoted_json_string(item, parts)
        elif isinstance(item, (list, tuple)):
            parts.append("[")
            for idx, elem in enumerate(item):
                if idx > 0:
                    parts.append(",")
                _emit(elem)
            parts.append("]")
        elif isinstance(item, Mapping):
            keys = list(item.keys())
            for k in keys:
                if type(k) is not str:
                    raise ValueError("JCS_SYNTAX_ERROR: object keys must be exact strings")
                _ensure_no_surrogates(k)
            ordered_keys = sorted(keys, key=lambda s: s.encode("utf-16-be"))
            parts.append("{")
            for idx, key in enumerate(ordered_keys):
                if idx > 0:
                    parts.append(",")
                _append_quoted_json_string(key, parts)
                parts.append(":")
                _emit(item[key])
            parts.append("}")
        else:
            raise ValueError(
                f"JCS_NUMBER_TOKEN_FORBIDDEN: non-string value {type(item).__name__} forbidden"
            )

    _emit(value)
    return "".join(parts).encode("utf-8")


def domain_separated_envelope_sha256(tag: str, body: Mapping[str, Any]) -> str:
    """Hash the UTF-8 tag, a NUL byte and the encoded body. The body must omit its own digest."""
    if type(tag) is not str or not tag or "\x00" in tag:
        raise ValueError("JCS_INVALID_DOMAIN_TAG: tag must be non-empty without NUL")
    if not isinstance(body, Mapping):
        raise ValueError("JCS_BODY_MUST_BE_OBJECT: body must be a JSON object")
    if "envelope_sha256" in body:
        raise ValueError("JCS_RESERVED_ENVELOPE_DIGEST_KEY: body must exclude envelope_sha256")
    canonical = canonical_jcs_bytes(body)
    return hashlib.sha256(tag.encode("utf-8") + b"\x00" + canonical).hexdigest()


_POSITIVE_CERTIFICATE_TAGS: dict[str, str] = {
    "ReportFactor": FACTOR_WITNESS_TAG,
    "ParitySolution": PARITY_SOLUTION_TAG,
    "Conjunction": CONJUNCTION_WITNESS_TAG,
}
_TASK_KIND_TO_CERT_KIND: dict[str, str] = {
    "ReportDescent": "ReportFactor",
    "ParityConsistency": "ParitySolution",
    "Conjunction": "Conjunction",
}


def _is_sha256_hex(text: Any) -> bool:
    return type(text) is str and _LOWERCASE_SHA256_HEX.fullmatch(text) is not None


def _is_nonempty_str(val: Any) -> bool:
    return type(val) is str and bool(val.strip())


def compute_report_descent_input_sha256(report_table: Mapping[str, Any]) -> str:
    """Commit to the normalized report records under the report-descent input tag."""
    if not isinstance(report_table, Mapping):
        raise ValueError("DESCENT_INPUT_INVALID: report_table must be a mapping")
    records = report_table.get("records")
    if not isinstance(records, list):
        raise ValueError("DESCENT_INPUT_INVALID: report_table.records must be a list")
    normalized: list[dict[str, str]] = []
    for rec in records:
        if not isinstance(rec, Mapping):
            raise ValueError("DESCENT_INPUT_INVALID: record must be a mapping")
        rid = rec.get("record_id")
        rep = rec.get("report")
        out = rec.get("readout")
        if type(rid) is not str or type(rep) is not str or type(out) is not str:
            raise ValueError("DESCENT_INPUT_INVALID: record fields must be strings")
        normalized.append({"readout": out, "record_id": rid, "report": rep})
    return domain_separated_envelope_sha256(REPORT_DESCENT_INPUT_TAG, {"records": normalized})


def compute_parity_system_input_sha256(parity_system: Mapping[str, Any]) -> str:
    """Commit to the column count, rows and right-hand side under the parity-system input tag."""
    if not isinstance(parity_system, Mapping):
        raise ValueError("PARITY_INPUT_INVALID: parity_system must be a mapping")
    num_cols = parity_system.get("num_cols")
    rows = parity_system.get("rows")
    rhs = parity_system.get("rhs")
    if not is_canonical_nonneg_decimal(num_cols):
        raise ValueError("PARITY_INPUT_INVALID: num_cols must be canonical decimal string")
    if not isinstance(rows, list) or not isinstance(rhs, list):
        raise ValueError("PARITY_INPUT_INVALID: rows and rhs must be lists")
    norm_rows: list[list[str]] = []
    for row in rows:
        if not isinstance(row, list) or not all(b in ("0", "1") and type(b) is str for b in row):
            raise ValueError("PARITY_INPUT_INVALID: row entries must be '0' or '1'")
        norm_rows.append(list(row))
    if not all(b in ("0", "1") and type(b) is str for b in rhs):
        raise ValueError("PARITY_INPUT_INVALID: rhs entries must be '0' or '1'")
    return domain_separated_envelope_sha256(
        PARITY_SYSTEM_INPUT_TAG,
        {"num_cols": num_cols, "rhs": list(rhs), "rows": norm_rows},
    )


def compute_allowed_channel_sha256(channel: Mapping[str, Any]) -> str:
    """Commit to the normalized channel ID, rule and values under the allowed-channel tag."""
    if not isinstance(channel, Mapping):
        raise ValueError("ALLOWED_CHANNEL_INVALID: channel must be a mapping")
    cid = channel.get("channel_id")
    rule = channel.get("rule_name")
    vals = channel.get("values")
    if type(cid) is not str or type(rule) is not str or not isinstance(vals, Mapping):
        raise ValueError("ALLOWED_CHANNEL_INVALID: channel_id/rule_name/values invalid")
    norm_vals: dict[str, str] = {}
    for k, v in vals.items():
        if type(k) is not str or type(v) is not str:
            raise ValueError("ALLOWED_CHANNEL_INVALID: channel values must be strings")
        norm_vals[k] = v
    return domain_separated_envelope_sha256(
        ALLOWED_CHANNEL_TAG,
        {"channel_id": cid, "rule_name": rule, "values": norm_vals},
    )


def _normalize_records(records: Any, label: str) -> list[dict[str, str]]:
    if not isinstance(records, list):
        raise ValueError(f"DESCENT_INPUT_INVALID: {label} records must be a list")
    normalized: list[dict[str, str]] = []
    for rec in records:
        if not isinstance(rec, Mapping):
            raise ValueError(f"DESCENT_INPUT_INVALID: {label} record must be a mapping")
        rid, rep, out = rec.get("record_id"), rec.get("report"), rec.get("readout")
        if type(rid) is not str or type(rep) is not str or type(out) is not str:
            raise ValueError(f"DESCENT_INPUT_INVALID: {label} record fields must be strings")
        normalized.append({"readout": out, "record_id": rid, "report": rep})
    return normalized


def _normalize_report_table(table: Any, label: str = "report_table") -> dict[str, Any]:
    if not isinstance(table, Mapping):
        raise ValueError(f"DESCENT_INPUT_INVALID: {label} must be a mapping")
    return {"records": _normalize_records(table.get("records"), label)}


def normalize_protected_report_records(value: Any) -> dict[str, Any]:
    """Normalize protected output records: a list of records or `{"records": [...]}`."""
    if isinstance(value, list):
        return {"records": _normalize_records(value, "protected_report_records")}
    if isinstance(value, Mapping):
        return _normalize_report_table(value, "protected_report_records")
    raise ValueError(
        "DESCENT_INPUT_INVALID: protected_report_records must be a list or {'records': [...]}"
    )


def _normalize_parity_system(sys: Any) -> dict[str, Any]:
    if not isinstance(sys, Mapping):
        raise ValueError("PARITY_INPUT_INVALID: parity_system must be a mapping")
    num_cols, rows, rhs = sys.get("num_cols"), sys.get("rows"), sys.get("rhs")
    if not is_canonical_nonneg_decimal(num_cols):
        raise ValueError("PARITY_INPUT_INVALID: num_cols must be canonical decimal string")
    if not isinstance(rows, list) or not isinstance(rhs, list):
        raise ValueError("PARITY_INPUT_INVALID: rows and rhs must be lists")
    norm_rows: list[list[str]] = []
    for row in rows:
        if not isinstance(row, list) or not all(type(b) is str and b in ("0", "1") for b in row):
            raise ValueError("PARITY_INPUT_INVALID: row entries must be '0' or '1'")
        norm_rows.append(list(row))
    if not all(type(b) is str and b in ("0", "1") for b in rhs):
        raise ValueError("PARITY_INPUT_INVALID: rhs entries must be '0' or '1'")
    return {"num_cols": num_cols, "rhs": list(rhs), "rows": norm_rows}


def _protected_from_request(descent_request: Mapping[str, Any]) -> dict[str, Any] | None:
    # Mirrors the Rust wire decoder: absent -> None; any present value must be a list or mapping.
    if "protected_report_records" not in descent_request:
        return None
    return normalize_protected_report_records(descent_request["protected_report_records"])


def normalize_semantic_task(
    task: Any, protected: Mapping[str, Any] | None = None
) -> dict[str, Any]:
    """Normalize a semantic task exactly as the Rust wire decoder does.

    A `ReportDescent` / `Conjunction` task without `report_table` derives it from the
    protected output records (when present)."""
    if not isinstance(task, Mapping):
        raise ValueError("DESCENT_INPUT_INVALID: task must be a mapping")
    kind = task.get("kind")

    def _table() -> dict[str, Any]:
        if "report_table" in task:
            return _normalize_report_table(task["report_table"])
        if protected is None:
            raise ValueError("DESCENT_INPUT_INVALID: missing task.report_table")
        return {"records": [dict(r) for r in protected["records"]]}

    if kind == "ReportDescent":
        return {"kind": "ReportDescent", "report_table": _table()}
    if kind == "ParityConsistency":
        return {
            "kind": "ParityConsistency",
            "parity_system": _normalize_parity_system(task.get("parity_system")),
        }
    if kind == "Conjunction":
        return {
            "kind": "Conjunction",
            "parity_system": _normalize_parity_system(task.get("parity_system")),
            "report_table": _table(),
        }
    raise ValueError(f"DESCENT_INPUT_INVALID: unknown task.kind {kind!r}")


def compute_semantic_task_sha256(normalized_task: Mapping[str, Any]) -> str:
    """Commit to the encoded normalized task under the semantic-task input tag."""
    return domain_separated_envelope_sha256(SEMANTIC_TASK_INPUT_TAG, normalized_task)


def _opt_str(value: Any, label: str) -> str | None:
    if value is None or type(value) is str:
        return value
    raise ValueError(f"DESCENT_INPUT_INVALID: {label} must be a string or null")


def _req_str(value: Any, label: str) -> str:
    if type(value) is not str:
        raise ValueError(f"DESCENT_INPUT_INVALID: {label} must be a string")
    return value


def normalize_descent_request(descent_request: Mapping[str, Any]) -> dict[str, Any]:
    """Normalize the full acceptance request for the shared Rust and Python commitment.

    Covers `schema_tag`, `run_id`, `task_scope`, `pinned_dag_sha256`, every pinned slot field,
    every claim field, every link, the normalized task, and `protected_report_records`.
    Excludes only advisory `cache_hit`, raw `receipt_files`, and repair-only `allowed_channels`.
    """
    if not isinstance(descent_request, Mapping):
        raise ValueError("DESCENT_INPUT_INVALID: descent_request must be a mapping")
    inventory = descent_request.get("pinned_inventory")
    claims = descent_request.get("claims")
    links = descent_request.get("links")
    if not isinstance(inventory, list) or not isinstance(claims, list) or not isinstance(links, list):
        raise ValueError("DESCENT_INPUT_INVALID: pinned_inventory, claims, links must be lists")
    norm_inventory: list[dict[str, Any]] = []
    for slot in inventory:
        if not isinstance(slot, Mapping):
            raise ValueError("DESCENT_INPUT_INVALID: pinned_inventory entry must be a mapping")
        norm_inventory.append(
            {
                "check_path": _opt_str(slot.get("check_path"), "check_path"),
                "claim_id": _req_str(slot.get("claim_id"), "claim_id"),
                "expected_payload_sha256": _opt_str(
                    slot.get("expected_payload_sha256"), "expected_payload_sha256"
                ),
                "receipt_role": _req_str(slot.get("receipt_role"), "receipt_role"),
                "task_scope": _req_str(slot.get("task_scope"), "task_scope"),
            }
        )
    norm_claims: list[dict[str, Any]] = []
    for claim in claims:
        if not isinstance(claim, Mapping):
            raise ValueError("DESCENT_INPUT_INVALID: claim must be a mapping")
        bucket = claim.get("bucket")
        if bucket not in _BUCKETS:
            raise ValueError("DESCENT_INPUT_INVALID: invalid claim bucket")
        holds_on = claim.get("holds_on")
        if not isinstance(holds_on, list) or not all(type(t) is str for t in holds_on):
            raise ValueError("DESCENT_INPUT_INVALID: holds_on must be a list of strings")
        raw_receipt = claim.get("receipt")
        if raw_receipt is None:
            receipt = None
        elif isinstance(raw_receipt, Mapping):
            receipt = {
                "check": _req_str(raw_receipt.get("check"), "receipt.check"),
                "sha256": _req_str(raw_receipt.get("sha256"), "receipt.sha256"),
            }
        else:
            raise ValueError("DESCENT_INPUT_INVALID: receipt must be a mapping or null")
        norm_claims.append(
            {
                "bucket": bucket,
                "claim_id": _req_str(claim.get("claim_id"), "claim_id"),
                "holds_on": list(holds_on),
                "receipt": receipt,
                "receipt_role": _req_str(claim.get("receipt_role"), "receipt_role"),
                "task_scope": _req_str(claim.get("task_scope"), "task_scope"),
            }
        )
    norm_links: list[dict[str, str]] = []
    for link in links:
        if not isinstance(link, Mapping):
            raise ValueError("DESCENT_INPUT_INVALID: link must be a mapping")
        norm_links.append(
            {"from": _req_str(link.get("from"), "from"), "to": _req_str(link.get("to"), "to")}
        )
    protected = _protected_from_request(descent_request)
    return {
        "claims": norm_claims,
        "links": norm_links,
        "pinned_dag_sha256": _req_str(descent_request.get("pinned_dag_sha256"), "pinned_dag_sha256"),
        "pinned_inventory": norm_inventory,
        "protected_report_records": protected,
        "run_id": _req_str(descent_request.get("run_id"), "run_id"),
        "schema_tag": REQUEST_COMMITMENT_TAG,
        "task": normalize_semantic_task(descent_request.get("task"), protected),
        "task_scope": _req_str(descent_request.get("task_scope"), "task_scope"),
    }


def compute_request_sha256(descent_request: Mapping[str, Any]) -> str:
    """Commit to the normalized request under the request-commitment tag."""
    return domain_separated_envelope_sha256(
        REQUEST_COMMITMENT_TAG, normalize_descent_request(descent_request)
    )


def _normalize_channel(channel: Any) -> dict[str, Any]:
    if not isinstance(channel, Mapping):
        raise ValueError("ALLOWED_CHANNEL_INVALID: channel must be a mapping")
    cid, rule, vals = channel.get("channel_id"), channel.get("rule_name"), channel.get("values")
    if type(cid) is not str or type(rule) is not str or not isinstance(vals, Mapping):
        raise ValueError("ALLOWED_CHANNEL_INVALID: channel_id/rule_name/values invalid")
    norm_vals: dict[str, str] = {}
    for k, v in vals.items():
        if type(k) is not str or type(v) is not str:
            raise ValueError("ALLOWED_CHANNEL_INVALID: channel values must be strings")
        norm_vals[k] = v
    return {"channel_id": cid, "rule_name": rule, "values": norm_vals}


def parse_allowed_channels_policy(
    descent_request: Mapping[str, Any],
) -> tuple[str, list[dict[str, Any]] | None]:
    """Mirror of Rust `AllowedChannelsPolicy`: absent -> automatic; list -> explicit
    (possibly empty, which the gate refuses with NO_ALLOWED_SEPARATING_CHANNEL);
    any other value (including null) -> ValueError."""
    if "allowed_channels" not in descent_request:
        return "automatic", None
    channels = descent_request["allowed_channels"]
    if not isinstance(channels, list):
        raise ValueError(
            "ALLOWED_CHANNELS_INVALID: allowed_channels must be an array when present"
        )
    return "explicit", [_normalize_channel(ch) for ch in channels]


def construct_alternating_separating_channel(
    channel_id: str, report_table: Mapping[str, Any]
) -> dict[str, Any]:
    """Python mirror of Rust `construct_alternating_separating_channel` (used only to verify
    that an automatic repair receipt selected exactly the constructive channel)."""
    records = _normalize_records(report_table.get("records"), "report_table")
    fibres: dict[str, list[dict[str, str]]] = {}
    for rec in records:
        fibres.setdefault(rec["report"], []).append(rec)
    values: dict[str, str] = {}
    for members in fibres.values():
        class_order: list[str] = []
        counts: dict[str, int] = {}
        for rec in members:
            if rec["readout"] not in counts:
                class_order.append(rec["readout"])
                counts[rec["readout"]] = 0
            counts[rec["readout"]] += 1
        ranked = sorted(
            ((counts[r], ordinal, r) for ordinal, r in enumerate(class_order)),
            key=lambda item: (-item[0], item[1]),
        )
        bit_by_readout = {r: ("0" if idx % 2 == 0 else "1") for idx, (_, _, r) in enumerate(ranked)}
        for rec in members:
            values[rec["record_id"]] = bit_by_readout[rec["readout"]]
    return {
        "channel_id": channel_id,
        "rule_name": "decreasing_multiplicity_alternating_bit",
        "values": values,
    }


def _count_unordered_residue_pairs(records: list[dict[str, str]]) -> int:
    count = 0
    for i, left in enumerate(records):
        for right in records[i + 1 :]:
            if left["report"] == right["report"] and left["readout"] != right["readout"]:
                count += 1
    return count


def _verify_slot_digest_records(records: Any) -> bool:
    if not isinstance(records, list):
        return False
    for item in records:
        if not isinstance(item, Mapping):
            return False
        if not _is_nonempty_str(item.get("claim_id")) or not _is_nonempty_str(
            item.get("receipt_role")
        ):
            return False
        if "payload_sha256" not in item:
            return False
        sha = item["payload_sha256"]
        if sha is not None and not _is_sha256_hex(sha):
            return False
    return True


def _verify_factor_witness_fields(cert: Mapping[str, Any]) -> bool:
    if (
        not _is_nonempty_str(cert.get("run_id"))
        or not _is_nonempty_str(cert.get("task_scope"))
        or not _is_sha256_hex(cert.get("pinned_dag_sha256"))
        or not _is_sha256_hex(cert.get("task_input_sha256"))
        or not _is_sha256_hex(cert.get("request_sha256"))
        or not is_canonical_nonneg_decimal(cert.get("inventory_len"))
        or not _verify_slot_digest_records(cert.get("payload_sha256s"))
    ):
        return False
    rows = cert.get("rows")
    if not isinstance(rows, list):
        return False
    inv_len = int(cert["inventory_len"])
    if len(rows) > inv_len:
        return False
    seen_reports: set[str] = set()
    for row in rows:
        if not isinstance(row, Mapping):
            return False
        rep = row.get("report")
        out = row.get("readout")
        if type(rep) is not str or type(out) is not str:
            return False
        if rep in seen_reports:
            return False
        seen_reports.add(rep)
    return True


def _verify_parity_solution_fields(cert: Mapping[str, Any]) -> bool:
    if (
        not _is_nonempty_str(cert.get("run_id"))
        or not _is_nonempty_str(cert.get("task_scope"))
        or not _is_sha256_hex(cert.get("pinned_dag_sha256"))
        or not _is_sha256_hex(cert.get("task_input_sha256"))
        or not _is_sha256_hex(cert.get("request_sha256"))
        or not is_canonical_nonneg_decimal(cert.get("num_rows"))
        or not is_canonical_nonneg_decimal(cert.get("num_cols"))
        or not _verify_slot_digest_records(cert.get("payload_sha256s"))
    ):
        return False
    sol = cert.get("solution_bits")
    if not isinstance(sol, list):
        return False
    if len(sol) != int(cert["num_cols"]):
        return False
    return all(type(b) is str and b in ("0", "1") for b in sol)


def _verify_abstention_receipt_fields(receipt: Mapping[str, Any]) -> bool:
    if (
        type(receipt.get("run_id")) is not str
        or type(receipt.get("task_scope")) is not str
        or type(receipt.get("pinned_dag_sha256")) is not str
        or not _is_sha256_hex(receipt.get("request_sha256"))
    ):
        return False
    stage = receipt.get("stage")
    rv = receipt.get("reason_variant")
    reason = receipt.get("reason")
    if stage not in ("STAGE_A", "STAGE_B") or not _is_nonempty_str(rv):
        return False
    if not isinstance(reason, Mapping):
        return False
    if stage == "STAGE_A":
        return (
            rv in ("ClaimOrBindingError", "OperationalRefused")
            and _is_nonempty_str(reason.get("code"))
            and type(reason.get("detail")) is str
            and "obstruction" not in reason
        )
    obs = reason.get("obstruction")
    if not isinstance(obs, Mapping):
        return False
    if rv == "SemanticObstruction::ReportResidue":
        return all(
            type(obs.get(k)) is str
            for k in (
                "left_index",
                "right_index",
                "left_record_id",
                "right_record_id",
                "shared_report",
                "left_readout",
                "right_readout",
            )
        )
    if rv == "SemanticObstruction::ParityDualMask":
        return (
            is_canonical_nonneg_decimal(obs.get("num_rows"))
            and is_canonical_nonneg_decimal(obs.get("num_cols"))
            and isinstance(obs.get("mask_bits"), list)
            and isinstance(obs.get("active_row_indices"), list)
        )
    return False


def verify_signed_envelope(
    envelope: Mapping[str, Any],
    expected_tag: str,
    *,
    allow_certificate_kind: bool = False,
) -> bool:
    """Verify `schema_version == expected_tag`, `authority_effect == 'None'`,
    and domain-separated `envelope_sha256`."""
    if not isinstance(envelope, Mapping):
        return False
    if envelope.get("authority_effect") != "None":
        return False
    tag = envelope.get("schema_version")
    recorded = envelope.get("envelope_sha256")
    if type(tag) is not str or tag != expected_tag or not _is_sha256_hex(recorded):
        return False
    if not allow_certificate_kind and "certificate_kind" in envelope:
        return False
    excluded = (
        ("envelope_sha256", "certificate_kind")
        if allow_certificate_kind
        else ("envelope_sha256",)
    )
    body = {key: val for key, val in envelope.items() if key not in excluded}
    try:
        expected = domain_separated_envelope_sha256(expected_tag, body)
    except ValueError:
        return False
    return expected == recorded


def verify_gate_decision_envelope(decision: Mapping[str, Any]) -> bool:
    """Verify integrity, strict schema-tag binding, and required identity/witness fields
    of a Rust `GateDecision` envelope."""
    if not isinstance(decision, Mapping):
        return False
    kind = decision.get("decision")
    if kind == "Admitted":
        if "receipt" in decision:
            return False
        cert = decision.get("certificate")
        if not isinstance(cert, Mapping):
            return False
        cert_kind = cert.get("certificate_kind")
        expected_tag = (
            _POSITIVE_CERTIFICATE_TAGS.get(cert_kind) if type(cert_kind) is str else None
        )
        if expected_tag is None:
            return False
        if not verify_signed_envelope(cert, expected_tag, allow_certificate_kind=True):
            return False
        if cert_kind == "ReportFactor":
            return _verify_factor_witness_fields(cert)
        if cert_kind == "ParitySolution":
            return _verify_parity_solution_fields(cert)
        if cert_kind == "Conjunction":
            factor = cert.get("factor")
            parity = cert.get("parity")
            return (
                isinstance(factor, Mapping)
                and isinstance(parity, Mapping)
                and verify_signed_envelope(
                    factor, FACTOR_WITNESS_TAG, allow_certificate_kind=False
                )
                and verify_signed_envelope(
                    parity, PARITY_SOLUTION_TAG, allow_certificate_kind=False
                )
                and _verify_factor_witness_fields(factor)
                and _verify_parity_solution_fields(parity)
                and _is_sha256_hex(cert.get("request_sha256"))
                and factor.get("request_sha256") == cert.get("request_sha256")
                and parity.get("request_sha256") == cert.get("request_sha256")
                and factor.get("run_id") == parity.get("run_id")
                and factor.get("task_scope") == parity.get("task_scope")
                and factor.get("pinned_dag_sha256") == parity.get("pinned_dag_sha256")
                and factor.get("payload_sha256s") == parity.get("payload_sha256s")
            )
        return False
    if kind == "Refused":
        if "certificate" in decision:
            return False
        receipt = decision.get("receipt")
        return (
            isinstance(receipt, Mapping)
            and verify_signed_envelope(
                receipt, ABSTENTION_RECEIPT_TAG, allow_certificate_kind=False
            )
            and _verify_abstention_receipt_fields(receipt)
        )
    return False


def _expected_request_slot_digests(descent_request: Mapping[str, Any]) -> list[dict[str, Any]] | None:
    inv = descent_request.get("pinned_inventory")
    claims = descent_request.get("claims")
    if not isinstance(inv, list) or not isinstance(claims, list):
        return None
    slot_map: dict[tuple[str, str], Mapping[str, Any]] = {}
    for slot in inv:
        if not isinstance(slot, Mapping):
            return None
        cid = slot.get("claim_id")
        role = slot.get("receipt_role")
        if not _is_nonempty_str(cid) or not _is_nonempty_str(role):
            return None
        key = (cid, role)
        if key in slot_map:
            return None
        slot_map[key] = slot
    expected: list[dict[str, Any]] = []
    for sub in claims:
        if not isinstance(sub, Mapping):
            return None
        cid = sub.get("claim_id")
        role = sub.get("receipt_role")
        if not _is_nonempty_str(cid) or not _is_nonempty_str(role):
            return None
        slot = slot_map.get((cid, role))
        if slot is None:
            return None
        expected.append(
            {
                "claim_id": cid,
                "receipt_role": role,
                "payload_sha256": slot.get("expected_payload_sha256"),
            }
        )
    return expected


def verify_gate_decision_matches_request(
    decision: Mapping[str, Any],
    descent_request: Mapping[str, Any],
) -> bool:
    """Verify that a signed Rust `GateDecision` binds to the exact `descent_request`:
    `run_id`, `task_scope`, `pinned_dag_sha256`, the full normalized `request_sha256`,
    expected `certificate_kind`, recomputed `task_input_sha256`(s), and slot digests."""
    if not verify_gate_decision_envelope(decision) or not isinstance(descent_request, Mapping):
        return False
    try:
        norm = normalize_descent_request(descent_request)
        expected_request_sha = compute_request_sha256(descent_request)
    except ValueError:
        return False
    req_run_id = norm["run_id"]
    req_scope = norm["task_scope"]
    req_dag = norm["pinned_dag_sha256"]

    if decision.get("decision") == "Refused":
        receipt = decision["receipt"]
        return (
            receipt.get("run_id") == req_run_id
            and receipt.get("task_scope") == req_scope
            and receipt.get("pinned_dag_sha256") == req_dag
            and receipt.get("request_sha256") == expected_request_sha
        )

    cert = decision["certificate"]
    task = norm["task"]
    expected_cert_kind = _TASK_KIND_TO_CERT_KIND.get(task["kind"])
    if expected_cert_kind is None or cert.get("certificate_kind") != expected_cert_kind:
        return False
    expected_slots = _expected_request_slot_digests(descent_request)
    if expected_slots is None:
        return False

    def _identity_ok(component: Mapping[str, Any]) -> bool:
        return (
            component.get("run_id") == req_run_id
            and component.get("task_scope") == req_scope
            and component.get("pinned_dag_sha256") == req_dag
            and component.get("request_sha256") == expected_request_sha
            and component.get("payload_sha256s") == expected_slots
        )

    try:
        if expected_cert_kind == "ReportFactor":
            return _identity_ok(cert) and cert.get(
                "task_input_sha256"
            ) == compute_report_descent_input_sha256(task["report_table"])
        if expected_cert_kind == "ParitySolution":
            return _identity_ok(cert) and cert.get(
                "task_input_sha256"
            ) == compute_parity_system_input_sha256(task["parity_system"])
        if expected_cert_kind == "Conjunction":
            factor = cert["factor"]
            parity = cert["parity"]
            return (
                cert.get("request_sha256") == expected_request_sha
                and _identity_ok(factor)
                and _identity_ok(parity)
                and factor.get("task_input_sha256")
                == compute_report_descent_input_sha256(task["report_table"])
                and parity.get("task_input_sha256")
                == compute_parity_system_input_sha256(task["parity_system"])
            )
    except ValueError:
        return False
    return False


_MIN_RESIDUE_KEYS = (
    "left_index",
    "right_index",
    "left_record_id",
    "right_record_id",
    "shared_report",
    "left_readout",
    "right_readout",
)


def verify_repair_progress_envelope(receipt: Mapping[str, Any]) -> bool:
    """Verify integrity, strict schema-tag binding, and required fields of a Rust
    `RepairProgressReceiptV1` envelope, including the full `selected_channel` and its digest."""
    if not isinstance(receipt, Mapping):
        return False
    if not verify_signed_envelope(
        receipt, REPAIR_PROGRESS_TAG, allow_certificate_kind=False
    ):
        return False
    if (
        not _is_nonempty_str(receipt.get("run_id"))
        or not _is_nonempty_str(receipt.get("task_scope"))
        or not _is_sha256_hex(receipt.get("pinned_dag_sha256"))
        or not _is_sha256_hex(receipt.get("initial_request_sha256"))
        or not _is_sha256_hex(receipt.get("initial_task_input_sha256"))
        or not _is_sha256_hex(receipt.get("refined_request_sha256"))
        or not _is_sha256_hex(receipt.get("refined_task_input_sha256"))
        or not is_canonical_nonneg_decimal(receipt.get("initial_residue_count"))
        or not is_canonical_nonneg_decimal(receipt.get("refined_residue_count"))
        or not _is_nonempty_str(receipt.get("selected_channel_id"))
        or not _is_nonempty_str(receipt.get("selected_channel_rule"))
        or not _is_sha256_hex(receipt.get("selected_channel_sha256"))
        or type(receipt.get("strict_progress")) is not bool
    ):
        return False
    try:
        selected = _normalize_channel(receipt.get("selected_channel"))
        selected_sha = compute_allowed_channel_sha256(selected)
    except ValueError:
        return False
    if (
        selected["channel_id"] != receipt["selected_channel_id"]
        or selected["rule_name"] != receipt["selected_channel_rule"]
        or selected_sha != receipt["selected_channel_sha256"]
    ):
        return False
    init_cnt = int(receipt["initial_residue_count"])
    ref_cnt = int(receipt["refined_residue_count"])
    if receipt["strict_progress"] is not (ref_cnt < init_cnt):
        return False
    obs = receipt.get("initial_obstruction")
    if not isinstance(obs, Mapping) or not all(type(obs.get(k)) is str for k in _MIN_RESIDUE_KEYS):
        return False
    refined = receipt.get("refined_decision")
    return isinstance(refined, Mapping) and verify_gate_decision_envelope(refined)


def _refine_report_with_channel_py(base_report: str, channel_id: str, channel_val: str) -> str:
    return (
        f"pair({len(base_report.encode('utf-8'))}:{base_report},"
        f"{len(channel_id.encode('utf-8'))}:{channel_id}={channel_val})"
    )


def _refine_records(
    records: list[dict[str, str]], channel: Mapping[str, Any]
) -> list[dict[str, str]] | None:
    values = channel["values"]
    refined: list[dict[str, str]] = []
    for rec in records:
        rid = rec["record_id"]
        if rid not in values:
            return None
        refined.append(
            {
                "readout": rec["readout"],
                "record_id": rid,
                "report": _refine_report_with_channel_py(
                    rec["report"], channel["channel_id"], values[rid]
                ),
            }
        )
    return refined


def verify_repair_progress_matches_request(
    progress: Mapping[str, Any],
    descent_request: Mapping[str, Any],
) -> bool:
    """Verify that a `RepairProgressReceiptV1` binds to `descent_request` on one path for both
    automatic and explicit channel policies:

    - identity and `initial_request_sha256` / `initial_task_input_sha256` match the request;
    - `selected_channel` equals the constructive automatic channel (when `allowed_channels` is
      absent) or exactly one catalog entry (when explicit);
    - the refined request rebuilt from `selected_channel` matches `refined_request_sha256`,
      `refined_task_input_sha256`, both residue counts, and `refined_decision`.
    """
    if not verify_repair_progress_envelope(progress) or not isinstance(descent_request, Mapping):
        return False
    try:
        norm = normalize_descent_request(descent_request)
        initial_request_sha = compute_request_sha256(descent_request)
        policy, channels = parse_allowed_channels_policy(descent_request)
        selected = _normalize_channel(progress["selected_channel"])
    except ValueError:
        return False
    if (
        progress.get("run_id") != norm["run_id"]
        or progress.get("task_scope") != norm["task_scope"]
        or progress.get("pinned_dag_sha256") != norm["pinned_dag_sha256"]
        or progress.get("initial_request_sha256") != initial_request_sha
    ):
        return False
    task = norm["task"]
    if task["kind"] not in ("ReportDescent", "Conjunction"):
        return False
    if progress.get("initial_task_input_sha256") != compute_semantic_task_sha256(task):
        return False

    base_records = task["report_table"]["records"]
    if policy == "automatic":
        try:
            expected = construct_alternating_separating_channel(
                "auto_alternating_bit", task["report_table"]
            )
        except ValueError:
            return False
        if selected != expected:
            return False
    else:
        if channels is None:
            return False
        seen_ids: set[str] = set()
        matches = []
        for ch in channels:
            if ch["channel_id"] in seen_ids:
                return False
            seen_ids.add(ch["channel_id"])
            if ch["channel_id"] == selected["channel_id"]:
                matches.append(ch)
        if len(matches) != 1 or matches[0] != selected:
            return False

    refined_records = _refine_records(base_records, selected)
    if refined_records is None:
        return False
    refined_task = {**task, "report_table": {"records": refined_records}}
    refined_request: dict[str, Any] = {**dict(descent_request), "task": refined_task}
    protected = norm["protected_report_records"]
    if protected is not None:
        refined_protected = _refine_records(protected["records"], selected)
        if refined_protected is None:
            return False
        refined_request["protected_report_records"] = {"records": refined_protected}
    try:
        refined_request_sha = compute_request_sha256(refined_request)
    except ValueError:
        return False
    if (
        progress.get("refined_request_sha256") != refined_request_sha
        or progress.get("refined_task_input_sha256") != compute_semantic_task_sha256(refined_task)
        or int(progress["initial_residue_count"]) != _count_unordered_residue_pairs(base_records)
        or int(progress["refined_residue_count"]) != _count_unordered_residue_pairs(refined_records)
    ):
        return False
    return verify_gate_decision_matches_request(progress["refined_decision"], refined_request)


@dataclass(frozen=True, slots=True)
class AdmittedSpecRecordV1:
    """YAML metadata; recorded status alone does not authenticate activation."""

    antibody_id: str
    canonical_name: str
    failure_class: str
    target_pattern: str
    governing_invariants: tuple[str, ...]
    adversarial_mutation_fixture: str
    repaired_invariant_fixture: str
    severity: str = "P0"
    pharmacy_status: str = "candidate"


@dataclass(frozen=True, slots=True)
class HellaObjectionV1:
    """Typed objection emitted by Hella during retinue debate candidate screening."""

    candidate_id: str
    blocking: bool
    antibody_id: str
    failure_class: str
    epitope_matched: str
    governing_invariants: tuple[str, ...]
    danger_signal_present: bool
    statement: str
    cause_of_death: str
    structured_critique: StructuredCritiqueV1
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, Any]:
        return {
            "candidate_id": self.candidate_id,
            "blocking": self.blocking,
            "antibody_id": self.antibody_id,
            "failure_class": self.failure_class,
            "epitope_matched": self.epitope_matched,
            "governing_invariants": list(self.governing_invariants),
            "danger_signal_present": self.danger_signal_present,
            "statement": self.statement,
            "cause_of_death": self.cause_of_death,
            "structured_critique": self.structured_critique.to_dict(),
            "authority_effect": self.authority_effect,
        }


DEFAULT_SELF_PANEL: tuple[str, ...] = (
    "# Clean reference fixture 1: Exact rational calculation\nfrom fractions import Fraction\nx = Fraction(1, 2)\n",
    "# Clean reference fixture 2: Bounded lattice model\ndef compute_chain(k: int) -> int:\n    return k * 2\n",
    "# Clean reference fixture 3: Hedged discrete state transition\ndef step(state: dict) -> dict:\n    return {'step': state.get('step', 0) + 1}\n",
)


class HellaDebateRole:
    """Diagnostic retinue screen; learned blocking requires a bound checker.

    Caller danger booleans are retained for call compatibility and never supply
    activation evidence. Inject the existing admitted OEEIS checker wrapper when
    a real admission/state/host-health composition is available.
    """

    def __init__(
        self,
        specs_dir: Path | None = None,
        thymus_gate: ThymusGate | None = None,
        *,
        candidate_checker: CandidateCheckerPort | None = None,
        source_reader: SourceFileReaderPort | None = None,
    ) -> None:
        self.thymus_gate = thymus_gate or ThymusGate(self_panel=DEFAULT_SELF_PANEL)
        self.specs_dir = specs_dir if specs_dir is not None else self._discover_specs_dir()
        self.candidate_checker = candidate_checker
        self.source_reader = source_reader or get_source_file_reader_port()

    @staticmethod
    def _discover_specs_dir() -> Path:
        return Path(__file__).resolve().parents[3] / "omega_engine_epistemic_immune_system/antibodies/specs"

    def _load_specs(self) -> tuple[AdmittedSpecRecordV1, ...]:
        if not self.specs_dir.is_dir():
            return ()
        records = []
        for _file_name, raw_bytes in self.source_reader.load_yaml_files(self.specs_dir):
            data = yaml.safe_load(raw_bytes.decode("utf-8", errors="strict"))
            if (
                type(data) is not dict
                or data.get("schema_version") != "omega.immune.antibody-spec.v1"
            ):
                raise ValueError("Malformed antibody diagnostic metadata")
            if any(
                type(data.get(key)) is not str or not data[key]
                for key in ("antibody_id", "target_pattern")
            ):
                raise ValueError("Antibody identity and pattern must be strings")
            if data.get("authority_effect") != "None":
                raise ValueError("Antibody metadata cannot carry authority")
            records.append(
                AdmittedSpecRecordV1(
                    antibody_id=data["antibody_id"],
                    canonical_name=data.get("canonical_name", data["antibody_id"]),
                    failure_class=data.get("failure_class", "unknown"),
                    target_pattern=data["target_pattern"],
                    governing_invariants=tuple(data.get("governing_invariants", ())),
                    adversarial_mutation_fixture=data.get("adversarial_mutation_fixture", ""),
                    repaired_invariant_fixture=data.get("repaired_invariant_fixture", ""),
                    severity=data.get("severity", "P0"),
                    pharmacy_status=data.get("pharmacy_status", "candidate"),
                )
            )
        return tuple(records)

    def load_admitted_specs(self) -> tuple[AdmittedSpecRecordV1, ...]:
        """Legacy metadata query; declared status is not authenticated activation."""
        return tuple(
            record for record in self._load_specs() if record.pharmacy_status == "admitted"
        )

    @staticmethod
    def _objection(
        candidate_id: str,
        statement: str,
        *,
        blocking: bool = False,
        antibody_id: str = "none",
        failure_class: str = "none",
        matched_text: str = "",
        invariants: tuple[str, ...] = (),
        danger_observed: bool = False,
    ) -> HellaObjectionV1:
        return HellaObjectionV1(
            candidate_id=candidate_id,
            blocking=blocking,
            antibody_id=antibody_id,
            failure_class=failure_class,
            epitope_matched=matched_text,
            governing_invariants=invariants,
            danger_signal_present=danger_observed,
            statement=statement,
            cause_of_death=f"KILLED_BY_HELLA: {antibody_id}" if blocking else "",
            structured_critique=StructuredCritiqueV1(
                status=CritiqueStatus.STRUCTURED,
                blocking=blocking,
                counterexample=statement if blocking or matched_text else "",
                challenge_kind="SECURITY",
            ),
        )

    def evaluate_candidate_patch(
        self,
        candidate_id: str,
        candidate_patch: bytes | str,
        *,
        host_danger_signal: bool = False,
        carrier_context: Mapping[str, Any] | None = None,
    ) -> HellaObjectionV1:
        del host_danger_signal  # A caller boolean is not independent host evidence.
        content = (
            candidate_patch if type(candidate_patch) is bytes else candidate_patch.encode("utf-8")
        )
        if self.candidate_checker is not None:
            checked = self.candidate_checker.check_candidate(
                run_key="hella:" + candidate_id,
                objective="Hella candidate screening",
                candidate_id=candidate_id,
                candidate_bytes=content,
                carrier_context=carrier_context,
            )
            if isinstance(checked, Err):
                return self._objection(
                    candidate_id,
                    "Hella checker unavailable: " + str(checked.error),
                    blocking=True,
                    antibody_id="checker-refusal",
                )
            if not isinstance(checked, Ok) or not isinstance(checked.value, CandidateCheckV1):
                return self._objection(
                    candidate_id,
                    "Hella checker returned no typed verdict",
                    blocking=True,
                    antibody_id="checker-unbound",
                )
            if not checked.value.binds(candidate_id, (sha256_ref(content),)):
                return self._objection(
                    candidate_id,
                    "Hella checker names foreign candidate bytes",
                    blocking=True,
                    antibody_id="checker-unbound",
                )
            if checked.value.verdict is CheckerVerdict.REJECTED:
                return self._objection(
                    candidate_id,
                    "Hella bound checker rejection: " + checked.value.reason,
                    blocking=True,
                    antibody_id=checked.value.checker_id,
                    failure_class="CHECKER_REJECTED",
                )
            if checked.value.verdict is CheckerVerdict.ACCEPTED:
                return self._objection(
                    candidate_id, "Hella independent checker result: " + checked.value.reason
                )
        try:
            text = content.decode("utf-8", errors="strict")
            for spec in self._load_specs():
                if spec.pharmacy_status in ("rejected", "retired"):
                    continue
                try:
                    pattern = compile_safe_pattern(spec.target_pattern)
                except UnsafePatternRefusal:
                    continue
                tolerance = self.thymus_gate.evaluate_rule(
                    DetectorRule(spec.antibody_id, spec.antibody_id, spec.target_pattern)
                )
                if not tolerance.is_admitted:
                    continue
                match = pattern.search(text)
                if match is not None:
                    return self._objection(
                        candidate_id,
                        "Hella diagnostic advisory (NOT_MEASURED): " + spec.antibody_id,
                        antibody_id=spec.antibody_id,
                        failure_class=spec.failure_class,
                        matched_text=match.group(0),
                        invariants=spec.governing_invariants,
                    )
        except (OSError, TypeError, ValueError, yaml.YAMLError) as exc:
            return self._objection(
                candidate_id, "Hella diagnostic unavailable (NOT_MEASURED): " + str(exc)
            )
        return self._objection(
            candidate_id,
            "Hella NOT_MEASURED: no bound challenge acceptance or activated learned veto",
        )

    def evaluate_descent_gate(
        self,
        descent_request: Mapping[str, Any],
        *,
        receipt_root: Path | str | None = None,
        native_port: NativeOperationPort | None = None,
    ) -> dict[str, Any]:
        """Consume the authoritative Rust Stage A / Stage B descent gate decision.

        Python encodes the number-free request and dispatches it to the native
        descent gate for comparison, slot binding and parity checks. It then
        verifies the returned envelope's authority effect and domain-separated digest.
        """
        port = native_port if native_port is not None else get_native_support_port()
        request_json = canonical_jcs_bytes(descent_request).decode("utf-8")
        payload: dict[str, Any] = {"request_json": request_json}
        if receipt_root is not None:
            payload["receipt_root"] = str(receipt_root)
        reply = invoke_native_support(port, "descent_gate_evaluate", **payload)
        if isinstance(reply, Err):
            raise ValueError(f"DESCENT_GATE_NATIVE_REFUSED: {reply.error.code}: {reply.error.message}")
        outcome = reply.value
        if not isinstance(outcome, Mapping) or not verify_gate_decision_envelope(outcome):
            raise ValueError("DESCENT_GATE_ENVELOPE_INVALID: native decision failed envelope verification")
        if not verify_gate_decision_matches_request(outcome, descent_request):
            raise ValueError(
                "DESCENT_GATE_REQUEST_MISMATCH: returned decision does not match submitted descent_request"
            )
        return dict(outcome)

    def run_obstruction_to_repair_cycle(
        self,
        descent_request: Mapping[str, Any],
        *,
        receipt_root: Path | str | None = None,
        native_port: NativeOperationPort | None = None,
    ) -> dict[str, Any]:
        """Run one complete live obstruction-to-repair cycle through the Rust gate.

        `allowed_channels` absent selects the constructive automatic channel; `[]` is an
        explicit empty catalog (refused by the gate); any other non-list value is refused here
        before dispatch, mirroring the Rust wire decoder."""
        parse_allowed_channels_policy(descent_request)
        port = native_port if native_port is not None else get_native_support_port()
        request_json = canonical_jcs_bytes(descent_request).decode("utf-8")
        payload: dict[str, Any] = {"request_json": request_json}
        if receipt_root is not None:
            payload["receipt_root"] = str(receipt_root)
        reply = invoke_native_support(port, "descent_gate_repair_cycle", **payload)
        if isinstance(reply, Err):
            raise ValueError(f"DESCENT_REPAIR_NATIVE_REFUSED: {reply.error.code}: {reply.error.message}")
        outcome = reply.value
        if not isinstance(outcome, Mapping):
            raise ValueError("DESCENT_REPAIR_ENVELOPE_INVALID: expected mapping outcome")
        if outcome.get("schema_version") == REPAIR_PROGRESS_TAG:
            if not verify_repair_progress_envelope(outcome):
                raise ValueError("DESCENT_REPAIR_ENVELOPE_INVALID: progress receipt digest mismatch")
            if not verify_repair_progress_matches_request(outcome, descent_request):
                raise ValueError(
                    "DESCENT_GATE_REQUEST_MISMATCH: repair progress receipt does not match descent_request"
                )
            return dict(outcome)
        if not verify_gate_decision_envelope(outcome):
            raise ValueError("DESCENT_REPAIR_ENVELOPE_INVALID: refusal decision digest mismatch")
        if not verify_gate_decision_matches_request(outcome, descent_request):
            raise ValueError(
                "DESCENT_GATE_REQUEST_MISMATCH: repair refusal does not match descent_request"
            )
        return dict(outcome)

    def screen_summary_collapse(
        self,
        candidate_id: str,
        descent_request: Mapping[str, Any],
        *,
        receipt_root: Path | str | None = None,
        native_port: NativeOperationPort | None = None,
    ) -> tuple[HellaObjectionV1, dict[str, Any]]:
        """Live Hella summary-collapse gate backed strictly by the Rust descent gate.

        Absence of a valid Rust `Admitted` positive certificate blocks summary collapse.
        """
        try:
            decision = self.evaluate_descent_gate(
                descent_request,
                receipt_root=receipt_root,
                native_port=native_port,
            )
        except ValueError as exc:
            objection = self._objection(
                candidate_id,
                f"Hella descent gate fail-closed refusal: {exc}",
                blocking=True,
                antibody_id="descent-gate-refusal",
                failure_class="OperationalRefused",
            )
            return objection, {
                "decision": "Refused",
                "summary_collapse_blocked": True,
                "error": str(exc),
                "authority_effect": "None",
            }

        if decision.get("decision") == "Admitted":
            cert = decision["certificate"]
            objection = self._objection(
                candidate_id,
                f"Hella descent gate admitted ({cert['certificate_kind']}, "
                f"envelope={cert['envelope_sha256']})",
                blocking=False,
                antibody_id="descent-gate-admitted",
                failure_class="none",
            )
            return objection, {**decision, "summary_collapse_blocked": False}

        receipt = decision["receipt"]
        reason_variant = str(receipt.get("reason_variant", "OperationalRefused"))
        stage = str(receipt.get("stage", "STAGE_A"))
        objection = self._objection(
            candidate_id,
            f"Hella descent gate blocked summary collapse at {stage} "
            f"({reason_variant}, envelope={receipt['envelope_sha256']})",
            blocking=True,
            antibody_id="descent-gate-blocked",
            failure_class=reason_variant,
        )
        return objection, {**decision, "summary_collapse_blocked": True}
