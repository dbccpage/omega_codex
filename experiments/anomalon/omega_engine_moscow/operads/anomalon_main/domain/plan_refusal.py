"""Owned refusal for a non-authorizing finite composition or selection."""

from .domain_error import DomainError


class PlanRefusal(DomainError, ValueError):
    def __init__(self, code: str, detail: str) -> None:
        self.detail = detail
        super().__init__(code, detail)
