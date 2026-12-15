"""
--- yaml
title: kernel_errors
file_name: kernel_errors.py
file_location: ~/anomalon/anomalon_kernel/domain/kernel_errors.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Kernel-wide error types. Moved from infrastructure to domain per Clean Architecture.
"""

from dataclasses import dataclass, field
from enum import Enum
from typing import Any


class ErrorCategory(str, Enum):
    VALIDATION = "validation"
    NOT_FOUND = "not_found"
    DATABASE = "database"
    PERMISSION = "permission"
    CONFLICT = "conflict"
    INTERNAL = "internal"
    DEPENDENCY = "dependency"
    TIMEOUT = "timeout"
    STRUCTURAL = "structural"


class ErrorCode(str, Enum):
    VALIDATION_REQUIRED_FIELD = "VALIDATION_REQUIRED_FIELD"
    VALIDATION_INVALID_VALUE = "VALIDATION_INVALID_VALUE"
    VALIDATION_INVALID_FORMAT = "VALIDATION_INVALID_FORMAT"
    VALIDATION_PAYLOAD_FAILED = "VALIDATION_PAYLOAD_FAILED"
    NOT_FOUND_AGENT = "NOT_FOUND_AGENT"
    NOT_FOUND_SKILL = "NOT_FOUND_SKILL"
    NOT_FOUND_WORKFLOW = "NOT_FOUND_WORKFLOW"
    NOT_FOUND_EVALUATION = "NOT_FOUND_EVALUATION"
    DATABASE_UNAVAILABLE = "DATABASE_UNAVAILABLE"
    DATABASE_QUERY_FAILED = "DATABASE_QUERY_FAILED"
    DATABASE_CONSTRAINT_VIOLATION = "DATABASE_CONSTRAINT_VIOLATION"
    INTERNAL_ERROR = "INTERNAL_ERROR"
    INTERNAL_CONFIGURATION = "INTERNAL_CONFIGURATION"
    STRUCTURAL_DISSONANCE = "STRUCTURAL_DISSONANCE"
    STRUCTURAL_SCHEMA_MISMATCH = "STRUCTURAL_SCHEMA_MISMATCH"


class StructuralDissonance(Exception):
    """Raised when data from DB or API does not match expected Pydantic schema."""

    def __init__(
        self,
        message: str,
        source: str = "unknown",
        expected_schema: str | None = None,
        actual_data: Any = None,
        validation_errors: list[dict[str, Any]] | None = None,
    ):
        self.source = source
        self.expected_schema = expected_schema
        self.actual_data = actual_data
        self.validation_errors = validation_errors or []
        super().__init__(f"StructuralDissonance[{source}]: {message}")


class DatabaseUnavailableError(Exception):
    """Raised when database is not available for operations."""


@dataclass
class KernelError:
    code: ErrorCode
    message: str
    details: dict[str, Any] = field(default_factory=dict)
    suggestions: list[str] = field(default_factory=list)

    @property
    def category(self) -> ErrorCategory:
        code_str = self.code.value
        if code_str.startswith("VALIDATION"):
            return ErrorCategory.VALIDATION
        if code_str.startswith("NOT_FOUND"):
            return ErrorCategory.NOT_FOUND
        if code_str.startswith("DATABASE"):
            return ErrorCategory.DATABASE
        if code_str.startswith("STRUCTURAL"):
            return ErrorCategory.STRUCTURAL
        return ErrorCategory.INTERNAL

    def to_dict(self) -> dict[str, Any]:
        return {
            "success": False,
            "error": {
                "code": self.code.value,
                "category": self.category.value,
                "message": self.message,
                "details": self.details,
                "suggestions": self.suggestions,
            },
        }


__all__ = [
    "DatabaseUnavailableError",
    "ErrorCategory",
    "ErrorCode",
    "KernelError",
    "StructuralDissonance",
]
