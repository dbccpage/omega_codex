"""Pure domain models for F5 Paper-from-DAG Compiler.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import hashlib
import json
from typing import Any, Dict, Tuple


def compute_dag_gate_receipt_sha256(receipt: Dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest of a DAG v2 gate receipt."""
    payload = {
        "schema_version": receipt.get("schema_version"),
        "target_id": receipt.get("target_id"),
        "target_kind": receipt.get("target_kind"),
        "status": receipt.get("status"),
        "checks": receipt.get("checks"),
        "lean_verification": receipt.get("lean_verification"),
        "evaluated_at_utc": receipt.get("evaluated_at_utc"),
    }
    raw = (
        json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        .replace("\r\n", "\n")
        .encode("utf-8")
    )
    return hashlib.sha256(raw).hexdigest()


class ClaimStrength(str, Enum):
    ESTABLISHED = "ESTABLISHED"
    CONDITIONAL = "CONDITIONAL"
    OWED = "OWED"
    IMAGINED = "IMAGINED"


class CorrespondenceStatus(str, Enum):
    MATCHED = "MATCHED"
    MISMATCH = "MISMATCH"
    STALE = "STALE"
    UNREVIEWED = "UNREVIEWED"


class LocatorHealth(str, Enum):
    PRESENT = "PRESENT"
    MISSING = "MISSING"
    HASH_MISMATCH = "HASH_MISMATCH"
    TRUNCATED = "TRUNCATED"
    UNVERIFIED_EXTERNAL = "UNVERIFIED_EXTERNAL"


@dataclass(frozen=True)
class DagCompileError:
    """Typed failure record for fail-closed Paper-from-DAG compilation."""

    code: str
    message: str
    http_status: int = 422
    details: Dict[str, Any] = field(default_factory=dict)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.code, self.message, self.http_status, self.details) == (
            other.code,
            other.message,
            other.http_status,
            other.details,
        )


@dataclass(frozen=True)
class CompiledClaimCard:
    """Five-field claim card derived from a verified DAG v2 node."""

    claim_id: str
    title: str
    statement: str
    bucket: str
    claim_strength: str
    has_owed_dependency: bool
    holds_on: Tuple[str, ...]
    countermodel: str
    subjects: Tuple[Dict[str, str], ...] = ()
    artifacts: Tuple[Dict[str, Any], ...] = ()

    def __post_init__(self) -> None:
        if not self.claim_id.strip():
            raise ValueError("claim_id cannot be empty")
        if not self.countermodel.strip():
            raise ValueError("countermodel cannot be empty")
        if self.claim_strength == ClaimStrength.ESTABLISHED.value and self.has_owed_dependency:
            raise ValueError("ESTABLISHED_ON_OWED: ESTABLISHED claim cannot depend on OWED node")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "claim_id": self.claim_id,
            "title": self.title,
            "statement": self.statement,
            "bucket": self.bucket,
            "claim_strength": self.claim_strength,
            "has_owed_dependency": self.has_owed_dependency,
            "holds_on": list(self.holds_on),
            "countermodel": self.countermodel,
            "subjects": [dict(s) for s in self.subjects],
            "artifacts": [dict(a) for a in self.artifacts],
        }


@dataclass(frozen=True)
class PaperCompileRequest:
    """Input request for compiling a curated DAG v2 subgraph into a paper package."""

    dag_ids: Tuple[str, ...]
    out_dir: str
    allow_conditional: bool = False
    include_imagined: bool = True
    paper_id: str | None = None
    title: str | None = None
    eadc: str = "EA:005.coda.001"
    workspace_root: str | None = None
    require_explicit_correspondence: bool = False

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.dag_ids,
            self.out_dir,
            self.allow_conditional,
            self.include_imagined,
            self.paper_id,
            self.title,
            self.eadc,
            self.workspace_root,
            self.require_explicit_correspondence,
        ) == (
            other.dag_ids,
            other.out_dir,
            other.allow_conditional,
            other.include_imagined,
            other.paper_id,
            other.title,
            other.eadc,
            other.workspace_root,
            other.require_explicit_correspondence,
        )


@dataclass(frozen=True)
class PaperCompileOutput:
    """Complete compiled paper artifact bundle and 52-point receipt."""

    paper_id: str
    sections: Tuple[Dict[str, Any], ...]
    claim_cards: Tuple[Dict[str, Any], ...]
    claim_ledger: Dict[str, Any]
    claim_ledger_yaml: str
    monograph_md: str
    references_md: str
    bibtex: str
    lean_census: Dict[str, Any]
    gate_52_receipt: Dict[str, Any]
    out_dir: str
    zip_path: str
    zip_sha256: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "paper_id": self.paper_id,
            "authority_effect": self.authority_effect,
            "sections": [dict(s) for s in self.sections],
            "claim_cards": [dict(c) for c in self.claim_cards],
            "claim_ledger": dict(self.claim_ledger),
            "claim_ledger_yaml": self.claim_ledger_yaml,
            "monograph_md": self.monograph_md,
            "references_md": self.references_md,
            "bibtex": self.bibtex,
            "lean_census": dict(self.lean_census),
            "gate_52_receipt": dict(self.gate_52_receipt),
        }


__all__ = [
    "ClaimStrength",
    "CompiledClaimCard",
    "CorrespondenceStatus",
    "DagCompileError",
    "LocatorHealth",
    "PaperCompileOutput",
    "PaperCompileRequest",
    "compute_dag_gate_receipt_sha256",
]
