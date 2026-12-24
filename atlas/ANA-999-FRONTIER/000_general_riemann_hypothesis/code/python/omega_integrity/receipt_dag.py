"""Immutable RawReceipt + Assessment DAG (Prime 000 / CODA style).

A later assessment may retract or reinterpret a receipt. It may not mutate it.
Payloads are deep-frozen at construction so nested dict/list mutation cannot
alter receipt_hash after the fact.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType
from typing import Any, Mapping, Sequence
import yaml


class ReceiptMismatch(Exception):
    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def deep_freeze(obj: Any) -> Any:
    """Recursively freeze mappings/sequences into immutable structures."""
    if obj is None or isinstance(obj, (str, bytes, int, float, bool)):
        return obj
    if isinstance(obj, Mapping):
        return MappingProxyType({str(k): deep_freeze(v) for k, v in obj.items()})
    if isinstance(obj, (list, tuple)):
        return tuple(deep_freeze(x) for x in obj)
    if isinstance(obj, set):
        return tuple(sorted(deep_freeze(x) for x in obj))
    # Fallback: stringify non-JSON-friendly objects into a stable leaf
    return str(obj)


def _to_jsonable(obj: Any) -> Any:
    if isinstance(obj, MappingProxyType) or isinstance(obj, Mapping):
        return {str(k): _to_jsonable(v) for k, v in obj.items()}
    if isinstance(obj, tuple):
        return [_to_jsonable(x) for x in obj]
    return obj


def _canonical_json(obj: Mapping[str, Any] | Any) -> bytes:
    return json.dumps(
        _to_jsonable(obj), sort_keys=True, separators=(",", ":"), default=str
    ).encode("utf-8")


def content_hash(obj: Mapping[str, Any] | Any) -> str:
    return hashlib.sha256(_canonical_json(obj)).hexdigest()


@dataclass(frozen=True)
class RawReceipt:
    """Immutable output of an executable.

    Nested parameters/environment/raw_output are deep-frozen at construction.
    Mutating the caller-owned source dict after construction does not affect
    the receipt or its hash.
    """

    producer_hash: str
    dependency_hashes: tuple[str, ...]
    parameters: Mapping[str, Any]
    environment: Mapping[str, Any]
    raw_output: Mapping[str, Any]
    schema_version: str = "1"

    def __post_init__(self) -> None:
        object.__setattr__(self, "producer_hash", str(self.producer_hash))
        object.__setattr__(
            self, "dependency_hashes", tuple(str(x) for x in self.dependency_hashes)
        )
        object.__setattr__(self, "parameters", deep_freeze(dict(self.parameters)))
        object.__setattr__(self, "environment", deep_freeze(dict(self.environment)))
        object.__setattr__(self, "raw_output", deep_freeze(dict(self.raw_output)))
        object.__setattr__(self, "schema_version", str(self.schema_version))

    def payload(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "producer_hash": self.producer_hash,
            "dependency_hashes": list(self.dependency_hashes),
            "parameters": _to_jsonable(self.parameters),
            "environment": _to_jsonable(self.environment),
            "raw_output": _to_jsonable(self.raw_output),
        }

    def raw_output_hash(self) -> str:
        return content_hash(self.raw_output)

    def receipt_hash(self) -> str:
        return content_hash(self.payload())


@dataclass(frozen=True)
class Assessment:
    """Mutable-in-time epistemic layer; never edits RawReceipt bytes."""

    depends_on_raw_receipt: str
    mathematical_object: str
    current_status: str
    reasons: tuple[str, ...]
    supersedes: tuple[str, ...] = ()
    invalidates: tuple[str, ...] = ()
    assessor: str = "omega_research_integrity"
    schema_version: str = "1"
    extra: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "reasons", tuple(self.reasons))
        object.__setattr__(self, "supersedes", tuple(self.supersedes))
        object.__setattr__(self, "invalidates", tuple(self.invalidates))
        object.__setattr__(self, "extra", deep_freeze(dict(self.extra)))

    def payload(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "depends_on_raw_receipt": self.depends_on_raw_receipt,
            "mathematical_object": self.mathematical_object,
            "current_status": self.current_status,
            "reasons": list(self.reasons),
            "supersedes": list(self.supersedes),
            "invalidates": list(self.invalidates),
            "assessor": self.assessor,
            "extra": _to_jsonable(self.extra),
        }

    def assessment_hash(self) -> str:
        return content_hash(self.payload())


def bind_assessment(receipt: RawReceipt, assessment: Assessment) -> None:
    if assessment.depends_on_raw_receipt != receipt.receipt_hash():
        raise ReceiptMismatch(
            "RECEIPT_MISMATCH",
            f"assessment depends_on {assessment.depends_on_raw_receipt[:12]}… "
            f"but receipt hash is {receipt.receipt_hash()[:12]}…",
        )


def verify_assessment_chain(
    receipt: RawReceipt,
    assessment: Assessment,
    *,
    expected_producer_hash: str | None = None,
) -> None:
    bind_assessment(receipt, assessment)
    if expected_producer_hash is not None:
        if receipt.producer_hash != expected_producer_hash:
            raise ReceiptMismatch(
                "PRODUCER_HASH_MISMATCH",
                f"expected producer {expected_producer_hash[:12]}… "
                f"got {receipt.producer_hash[:12]}…",
            )


def refuse_raw_mutation(
    original: RawReceipt,
    candidate_payload: Mapping[str, Any],
) -> None:
    """Any change to raw fields must not keep the same receipt_hash claim."""
    new_hash = content_hash(dict(candidate_payload))
    if new_hash != original.receipt_hash() and candidate_payload.get(
        "claimed_receipt_hash"
    ) == original.receipt_hash():
        raise ReceiptMismatch(
            "RAW_MUTATION_WITH_STALE_HASH",
            "raw payload changed but claimed_receipt_hash left unchanged",
        )


def file_sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _load_defect_cycles(playpen: Path | str) -> dict[int, tuple[str, str]]:
    """Load cycle-level defect annotations from defect_ledger.yaml with defaults."""
    defect_cycles: dict[int, tuple[str, str]] = {
        1: ("INVALID", "DEF-C001-SUPPORT-TRUNC: support truncation"),
        2: ("RETRACTED", "DEF-C002-C003-INHERIT: broken convolution window"),
        3: ("RETRACTED", "DEF-C002-C003-INHERIT: breaks phi>=0"),
        6: ("PROVENANCE_BROKEN", "DEF-C006-SOURCE-RESULT-FORK: parameter mismatch"),
        7: ("PROVENANCE_BROKEN", "DEF-C007-ALGORITHM-FORK: algorithm fork"),
        12: ("SUPERSEDED", "FIN-NEG-003: residual floor"),
        14: ("SUPERSEDED", "FIN-NEG-004: residual floor"),
        18: ("PROVENANCE_BROKEN", "DEF-C018-SEMANTIC-MISMATCH: receipt patched independently"),
        21: ("ALGORITHM_BUG", "DEF-C021-BOUNDED-SEARCH-SENTINEL: sentinel ceiling as found"),
        25: ("PREMISE_FALSE", "DEF-C025-C026-C030-M4-BELOW-TRUE: sampled M4 premise false"),
        26: ("PREMISE_FALSE", "DEF-C025-C026-C030-M4-BELOW-TRUE: sampled M4 premise false"),
        29: ("INVALID_TOPOLOGY", "DEF-C029-WRONG-TOPOLOGY: wrong topology for density"),
        30: ("REFUTED_AS_STATED", "DEF-C030-C035-ORIGIN-JET: origin-jet lock"),
        31: ("PREMISE_FALSE", "DEF-C025-C026-C030-M4-BELOW-TRUE: sampled M4 premise false"),
        32: ("PREMISE_FALSE", "DEF-C025-C026-C030-M4-BELOW-TRUE: sampled M4 premise false"),
        33: ("PREMISE_FALSE", "DEF-C025-C026-C030-M4-BELOW-TRUE: sampled M4 premise false"),
        37: ("INVALID_EXPERIMENT_DESIGN", "DEF-C037-CARRIER-MISMATCH: carrier mismatch in nesting test"),
    }
    ledger_path = Path(playpen) / "omega_integrity" / "defect_ledger.yaml"
    if ledger_path.is_file():
        try:
            dl = yaml.safe_load(ledger_path.read_text(encoding="utf-8")) or {}
            for item in dl.get("defects", []):
                def_id = item.get("id", "")
                status_raw = item.get("status", "")
                if status_raw in ("ACCEPTED_GOOD", "ACCEPTED_CREDIBLE_EXPERIMENTAL"):
                    continue
                summary = str(item.get("summary", "")).strip().split("\n")[0]
                status = status_raw.replace("ACCEPTED_", "")
                for cyc_str in item.get("cycles", []):
                    m = re.search(r"(\d+)", cyc_str)
                    if m:
                        cyc_num = int(m.group(1))
                        defect_cycles[cyc_num] = (status, f"{def_id}: {summary}")
        except (yaml.YAMLError, OSError, ValueError):
            pass
    return defect_cycles


def validate_all_experiment_receipts(playpen: Path | str) -> dict[str, Any]:
    """Associate current bytes; do not infer execution or mathematical validity.

    Retrospectively recorded producer hashes are retained as metadata.
    Hashing the neighbouring current script cannot establish its execution.
    No known defect is not evidence of a successful replay.
    """
    experiments_dir = Path(playpen) / "experiments"
    defect_cycles = _load_defect_cycles(playpen)
    results = sorted(experiments_dir.glob("exp_*_result.json"), key=lambda p: p.as_posix())
    bound = {}
    for res_path in results:
        base = res_path.name.replace("_result.json", "")
        script_path = experiments_dir / f"{base}.py"
        if not script_path.is_file():
            raise FileNotFoundError(f"producer script missing for {res_path.name}")
        current_prod_hash = file_sha256(str(script_path))
        data = json.loads(res_path.read_text(encoding="utf-8"))
        recorded_prod_hash = data.get("producer_sha256") or data.get("producer_hash")
        if recorded_prod_hash is not None and (
            not isinstance(recorded_prod_hash, str)
            or re.fullmatch(r"[0-9a-fA-F]{64}", recorded_prod_hash) is None
        ):
            raise ReceiptMismatch(
                "MALFORMED_RECORDED_PRODUCER_HASH",
                f"receipt {res_path.name}: expected SHA256 or unrecorded metadata",
            )
        cycle = data.get("cycle")
        if cycle is None:
            m = re.search(r"c0?(\d+)", base)
            cycle = int(m.group(1)) if m else 0
        status, reason = defect_cycles.get(cycle, ("REPLAY_NOT_VERIFIED", "current-file association only; execution and dependencies not verified"))
        params = {k: v for k, v in data.items() if k in ("N", "M", "L", "T0", "nt", "ng", "recipe", "basis", "method")}
        raw = RawReceipt(
            producer_hash=recorded_prod_hash or "UNRECORDED",
            dependency_hashes=(),
            parameters=params,
            environment={},
            raw_output=data,
        )
        assessment = Assessment(
            depends_on_raw_receipt=raw.receipt_hash(),
            mathematical_object=str(data.get("type", "experiment_result")),
            current_status=status,
            reasons=(reason,),
        )
        bind_assessment(raw, assessment)
        # A strict expected-producer assertion belongs to verify_assessment_chain
        # when a caller actually has that expectation. Historical file association
        # must neither invent it nor label a mismatch a successful execution.
        verify_assessment_chain(raw, assessment)
        bound[base] = {
            "receipt_hash": raw.receipt_hash(),
            "producer_hash": recorded_prod_hash,
            "recorded_producer_hash": recorded_prod_hash,
            "current_source_sha256": current_prod_hash,
            "producer_hash_matches_current_bytes": (
                recorded_prod_hash is not None
                and recorded_prod_hash.lower() == current_prod_hash
            ),
            "status": status,
            "execution_verified": False,
            "association_kind": "CURRENT_FILES_NOT_PRODUCER_PROVENANCE",
        }
    return bound
