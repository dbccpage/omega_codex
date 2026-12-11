"""A proposed external source span violates its type, framing or custody contract."""

from .domain_error import DomainError


class InvalidSpanError(DomainError, ValueError):
    pass
