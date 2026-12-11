from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple
from .oeop_domain_error import OeopDomainError


@dataclass(frozen=True)
class DomainInvariantError(OeopDomainError, ValueError):
    pass
