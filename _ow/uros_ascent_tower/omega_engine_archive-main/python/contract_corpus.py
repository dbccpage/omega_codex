"""Contract corpus loader for the Python omega_contracts mirror.

This is the practical QA surface over the mirrored YAML/Markdown corpus. It
is deliberately evidence-only: loading or validating a contract document does
not promote authority.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Mapping

PACKAGE_ROOT = Path(__file__).resolve().parent
CONTRACT_CORPUS_ROOT = PACKAGE_ROOT / "contract_canonical_definitions"
MIRROR_MANIFEST_PATH = PACKAGE_ROOT / "MIRROR_MANIFEST.json"

REQUIRED_FILE_CONTRACT_FIELDS = (
    "schema_version",
    "contract_id",
    "status",
    "authority_effect",
)


@dataclass(frozen=True)
class CorpusItem:
    path: Path
    relpath: str
    sha256: str
    text: str
    parsed: Mapping[str, Any] | None = None


@dataclass(frozen=True)
class ContractValidationIssue:
    relpath: str
    severity: str
    code: str
    message: str


@dataclass(frozen=True)
class ContractValidationReport:
    total_documents: int
    checked_yaml: int
    issues: tuple[ContractValidationIssue, ...] = field(default_factory=tuple)

    @property
    def ok(self) -> bool:
        return not any(issue.severity == "error" for issue in self.issues)

    def summary_dict(self) -> dict[str, Any]:
        return {
            "total_documents": self.total_documents,
            "checked_yaml": self.checked_yaml,
            "errors": sum(1 for issue in self.issues if issue.severity == "error"),
            "warnings": sum(1 for issue in self.issues if issue.severity == "warning"),
            "ok": self.ok,
        }


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def corpus_paths(
    root: Path | None = None, suffixes: tuple[str, ...] = (".yaml", ".yml", ".md")
) -> tuple[Path, ...]:
    base = root or CONTRACT_CORPUS_ROOT
    if not base.exists():
        return ()
    return tuple(
        sorted(
            p for p in base.rglob("*") if p.is_file() and p.suffix.lower() in suffixes
        )
    )


def load_manifest() -> tuple[Mapping[str, Any], ...]:
    if not MIRROR_MANIFEST_PATH.exists():
        return ()
    payload = json.loads(MIRROR_MANIFEST_PATH.read_text(encoding="utf-8"))
    if isinstance(payload, Mapping) and isinstance(payload.get("files"), list):
        return tuple(payload["files"])
    if isinstance(payload, list):
        return tuple(payload)
    return ()


def _parse_yaml(text: str) -> Mapping[str, Any] | None:
    try:
        import yaml  # type: ignore
    except Exception:
        return None
    loaded = yaml.safe_load(text)
    return loaded if isinstance(loaded, Mapping) else None


def load_corpus_item(path: Path) -> CorpusItem:
    text = path.read_text(encoding="utf-8", errors="replace")
    parsed = _parse_yaml(text) if path.suffix.lower() in {".yaml", ".yml"} else None
    return CorpusItem(
        path=path,
        relpath=path.relative_to(PACKAGE_ROOT).as_posix(),
        sha256=sha256_text(text),
        text=text,
        parsed=parsed,
    )


def iter_corpus_items(root: Path | None = None) -> Iterable[CorpusItem]:
    for path in corpus_paths(root):
        yield load_corpus_item(path)


def corpus_hash(root: Path | None = None) -> str:
    h = hashlib.sha256()
    for item in iter_corpus_items(root):
        h.update(item.relpath.encode("utf-8"))
        h.update(b"\\0")
        h.update(item.sha256.encode("ascii"))
        h.update(b"\\n")
    return h.hexdigest()


def validate_file_contract_item(
    item: CorpusItem,
) -> tuple[ContractValidationIssue, ...]:
    if item.path.suffix.lower() not in {".yaml", ".yml"}:
        return ()
    if item.parsed is None:
        return (
            ContractValidationIssue(
                item.relpath,
                "warning",
                "YAML_NOT_PARSED",
                "Install PyYAML for structural validation.",
            ),
        )
    data = item.parsed
    schema_version = str(data.get("schema_version", ""))
    if schema_version != "omega.file_contract.v1":
        return ()
    issues: list[ContractValidationIssue] = []
    for field_name in REQUIRED_FILE_CONTRACT_FIELDS:
        if field_name not in data:
            issues.append(
                ContractValidationIssue(
                    item.relpath,
                    "error",
                    "MISSING_FIELD",
                    f"Missing required field: {field_name}",
                )
            )
    if "title" not in data:
        issues.append(
            ContractValidationIssue(
                item.relpath,
                "warning",
                "MISSING_TITLE",
                "Missing optional title field accepted for current Rust corpus parity.",
            )
        )
    authority_effect = data.get("authority_effect")
    if authority_effect not in {
        "none",
        "evidence_only",
        "fact_only",
        "diagnostic_only",
        "requires_evaluator",
        "requests_decision",
        "authorizes_transition",
        "state_transition",
    }:
        issues.append(
            ContractValidationIssue(
                item.relpath,
                "error",
                "UNKNOWN_AUTHORITY_EFFECT",
                f"Unknown authority_effect: {authority_effect!r}",
            )
        )
    if data.get("customer_claim_allowed") is True and authority_effect in {
        "none",
        "evidence_only",
    }:
        issues.append(
            ContractValidationIssue(
                item.relpath,
                "warning",
                "CUSTOMER_CLAIM_WITH_LOW_AUTHORITY",
                "customer_claim_allowed is true but authority_effect is evidence-only or none.",
            )
        )
    return tuple(issues)


def validate_contract_corpus(root: Path | None = None) -> ContractValidationReport:
    items = tuple(iter_corpus_items(root))
    yaml_items = tuple(
        item for item in items if item.path.suffix.lower() in {".yaml", ".yml"}
    )
    issues: list[ContractValidationIssue] = []
    for item in yaml_items:
        issues.extend(validate_file_contract_item(item))
    return ContractValidationReport(
        total_documents=len(items), checked_yaml=len(yaml_items), issues=tuple(issues)
    )
