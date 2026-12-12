"""Operad audit error definition."""

from __future__ import annotations


class OperadAuditError(ValueError):
    """The audit cannot produce a verdict from what it was given."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"OPERAD_AUDIT_ERROR[{code}]: {detail}")
        self.code = code
        self.detail = detail
