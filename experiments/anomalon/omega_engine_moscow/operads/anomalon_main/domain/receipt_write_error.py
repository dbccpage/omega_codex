"""Failures of governed receipt publication."""

from .domain_error import DomainError


class ReceiptWriteError(DomainError):
    """Receipt destination policy or persistence refused publication."""
