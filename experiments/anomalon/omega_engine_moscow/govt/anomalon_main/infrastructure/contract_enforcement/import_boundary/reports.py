"""Typed evidence produced by the contract import boundary."""

from __future__ import annotations

import ast
from dataclasses import asdict, dataclass, field

from .policy import (
    _FORBIDDEN_CODES,
    _RETIRED_ROOT_TARGETS,
    DELETED_CONTRACT_NAMESPACE,
    REPORT_SCHEMA_VERSION,
    RETIRED_FOUNDATION_MODULES,
)


@dataclass(frozen=True, slots=True)
class ImportBoundaryViolation:
    """One deterministic, evidence-only import-boundary finding."""

    path: str
    line: int
    column: int
    code: str
    target: str
    detail: str
    authority_effect: None = field(default=None, init=False)
    creates_execution_authority: bool = field(default=False, init=False)

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


@dataclass(frozen=True, slots=True)
class ContractImportBoundaryReport:
    """Deterministic aggregate over one filesystem audit."""

    root: str
    scanned_files: int
    violations: tuple[ImportBoundaryViolation, ...]
    schema_version: str = field(default=REPORT_SCHEMA_VERSION, init=False)
    authority_effect: None = field(default=None, init=False)
    creates_execution_authority: bool = field(default=False, init=False)

    @property
    def is_clean(self) -> bool:
        return not self.violations

    @property
    def forbidden_imports(self) -> tuple[ImportBoundaryViolation, ...]:
        return tuple(item for item in self.violations if item.code in _FORBIDDEN_CODES)

    def to_dict(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "creates_execution_authority": self.creates_execution_authority,
            "root": self.root,
            "scanned_files": self.scanned_files,
            "schema_version": self.schema_version,
            "status": "CLEAN" if self.is_clean else "REFUSED",
            "violations": [item.to_dict() for item in self.violations],
        }


def _is_deleted_target(target: str) -> bool:
    if target == DELETED_CONTRACT_NAMESPACE or target.startswith("omega_contracts."):
        return True
    if not target.startswith("omega_engine.crates."):
        return False
    return target in _RETIRED_ROOT_TARGETS or any(
        target == prefix or target.startswith(f"{prefix}.") for prefix in RETIRED_FOUNDATION_MODULES
    )


def _from_import_module(node: ast.ImportFrom, source_path: str) -> str:
    """Resolve syntactic relative imports against the audited repository path.

    This does not execute Python's import machinery or infer arbitrary search
    paths. In-memory callers without a path must supply absolute imports.
    """
    if not node.level:
        return node.module or ""
    normalized = source_path.replace("\\", "/")
    if not normalized.endswith(".py"):
        return ""
    package = normalized.split("/")[:-1]
    if node.level > len(package):
        return ""
    prefix = package[: len(package) - node.level + 1]
    return ".".join((*prefix, *((node.module or "").split(".") if node.module else ())))


def _location(node: ast.AST) -> tuple[int, int]:
    line = getattr(node, "lineno", None)
    column = getattr(node, "col_offset", None)
    return (
        max(int(line), 0) if line is not None else 0,
        max(int(column) + 1, 0) if column is not None else 0,
    )


def _violation(
    *,
    path: str,
    node: ast.AST | None,
    code: str,
    target: str,
    detail: str,
    line: int | None = None,
    column: int | None = None,
) -> ImportBoundaryViolation:
    node_line, node_column = _location(node) if node is not None else (0, 0)
    return ImportBoundaryViolation(
        path=path,
        line=node_line if line is None else line,
        column=node_column if column is None else column,
        code=code,
        target=target,
        detail=detail,
    )
