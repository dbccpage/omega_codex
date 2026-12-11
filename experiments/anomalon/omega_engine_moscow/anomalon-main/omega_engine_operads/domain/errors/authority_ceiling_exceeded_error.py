from __future__ import annotations

from dataclasses import dataclass

from .oeop_domain_error import OeopDomainError


@dataclass(frozen=True)
class AuthorityCeilingExceededError(OeopDomainError, ValueError):
    pass
