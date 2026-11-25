"""Receipt-shaped data models shared by the Omega/DDA workbench.

These models preserve the scope of a local program run. A report can show
that a fixed input was processed; it is not a theorem, publication record, or
authority grant.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Optional, Sequence

from apps.codex_papers.domain.workbench.codec import (
    freeze_value,
    hash_value,
    require_count,
    require_flag,
    require_relative_path,
    require_text,
    to_jsonable,
)

__all__ = [
    "DemoCase",
    "DemoReport",
    "DemoRun",
    "PaperRecord",
    "SourceDescriptor",
]


@dataclass(frozen=True)
class SourceDescriptor:
    """A source file the workbench may inspect. ``relative_path`` is repo-relative."""

    identifier: str
    label: str
    relative_path: Path
    optional_dependency: Optional[str] = None

    def __post_init__(self) -> None:
        require_text(self.identifier, "identifier")
        require_text(self.label, "label")
        require_relative_path(self.relative_path, "relative_path")
        if self.optional_dependency is not None:
            require_text(self.optional_dependency, "optional_dependency")

    def path(self, repository_root: Path) -> Path:
        """Join this descriptor to an already resolved repository root. No I/O."""

        if not isinstance(repository_root, Path):
            raise TypeError("repository_root must be pathlib.Path")
        return repository_root / self.relative_path

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.identifier == other.identifier
            and self.label == other.label
            and self.relative_path == other.relative_path
            and self.optional_dependency == other.optional_dependency
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.identifier,
                self.label,
                self.relative_path,
                self.optional_dependency,
            )
        )


@dataclass(frozen=True)
class PaperRecord:
    """Read-only file inventory for one paper folder that supplies workbench sources."""

    directory_name: str
    relative_path: Path
    readme_present: bool
    python_file_count: int
    lean_file_count: int
    verifier_present: bool

    def __post_init__(self) -> None:
        require_text(self.directory_name, "directory_name")
        require_relative_path(self.relative_path, "relative_path")
        require_flag(self.readme_present, "readme_present")
        require_flag(self.verifier_present, "verifier_present")
        require_count(self.python_file_count, "python_file_count")
        require_count(self.lean_file_count, "lean_file_count")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.directory_name == other.directory_name
            and self.relative_path == other.relative_path
            and self.readme_present == other.readme_present
            and self.python_file_count == other.python_file_count
            and self.lean_file_count == other.lean_file_count
            and self.verifier_present == other.verifier_present
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.directory_name,
                self.relative_path,
                self.readme_present,
                self.python_file_count,
                self.lean_file_count,
                self.verifier_present,
            )
        )

    def to_dict(self) -> dict[str, object]:
        return {
            "directory_name": self.directory_name,
            "relative_path": self.relative_path.as_posix(),
            "readme_present": self.readme_present,
            "python_file_count": self.python_file_count,
            "lean_file_count": self.lean_file_count,
            "verifier_present": self.verifier_present,
            "inventory_scope": (
                "file presence only; cache, virtualenv, vendor, and build trees are excluded"
            ),
        }


@dataclass(frozen=True)
class DemoCase:
    """One deterministic positive or near-miss input for a demo operation."""

    case_id: str
    expectation: str
    outcome: Mapping[str, Any]

    def __post_init__(self) -> None:
        require_text(self.case_id, "case_id")
        require_text(self.expectation, "expectation")
        if not isinstance(self.outcome, Mapping):
            raise ValueError("outcome must be a mapping")
        object.__setattr__(self, "outcome", freeze_value(self.outcome))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.case_id == other.case_id
            and self.expectation == other.expectation
            and self.outcome == other.outcome
        )

    def __hash__(self) -> int:
        return hash((type(self), self.case_id, self.expectation, hash_value(self.outcome)))

    def to_dict(self) -> dict[str, Any]:
        return {
            "case_id": self.case_id,
            "expectation": self.expectation,
            "outcome": to_jsonable(dict(self.outcome)),
        }


@dataclass(frozen=True)
class DemoReport:
    """A source-scoped report assembled by one named demo."""

    operation: str
    title: str
    source_id: str
    source_path: str
    source_available: bool
    scope: str
    cases: tuple[DemoCase, ...]
    notes: tuple[str, ...] = ()
    source_error: str = ""

    def __post_init__(self) -> None:
        require_text(self.operation, "operation")
        require_text(self.title, "title")
        require_text(self.source_id, "source_id")
        require_text(self.source_path, "source_path")
        require_text(self.scope, "scope")
        require_flag(self.source_available, "source_available")
        if type(self.source_error) is not str:
            raise ValueError("source_error must be a string")
        if type(self.cases) is not tuple or any(type(case) is not DemoCase for case in self.cases):
            raise ValueError("cases must be a tuple of DemoCase")
        if type(self.notes) is not tuple or any(type(note) is not str for note in self.notes):
            raise ValueError("notes must be a tuple of strings")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.operation == other.operation
            and self.title == other.title
            and self.source_id == other.source_id
            and self.source_path == other.source_path
            and self.source_available == other.source_available
            and self.scope == other.scope
            and self.cases == other.cases
            and self.notes == other.notes
            and self.source_error == other.source_error
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.operation,
                self.title,
                self.source_id,
                self.source_path,
                self.source_available,
                self.scope,
                self.cases,
                self.notes,
                self.source_error,
            )
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": "None",
            "operation": self.operation,
            "title": self.title,
            "source": {
                "identifier": self.source_id,
                "path": self.source_path,
                "available": self.source_available,
                "error": self.source_error or None,
            },
            "scope": self.scope,
            "cases": [case.to_dict() for case in self.cases],
            "notes": list(self.notes),
        }


@dataclass(frozen=True)
class DemoRun:
    """A reproducible collection of reports suitable for JSON or JSONL output."""

    reports: tuple[DemoReport, ...]

    def __post_init__(self) -> None:
        if type(self.reports) is not tuple or any(type(report) is not DemoReport for report in self.reports):
            raise ValueError("reports must be a tuple of DemoReport")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.reports == other.reports

    def __hash__(self) -> int:
        return hash((type(self), self.reports))

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": "None",
            "report_count": len(self.reports),
            "reports": [report.to_dict() for report in self.reports],
        }

    def trace_records(self) -> Sequence[dict[str, Any]]:
        """Return one compact record per report for a replayable JSONL trace."""

        records = []
        for report in self.reports:
            records.append(
                {
                    "authority_effect": "None",
                    "operation": report.operation,
                    "source_id": report.source_id,
                    "source_available": report.source_available,
                    "case_ids": [case.case_id for case in report.cases],
                }
            )
        return records
