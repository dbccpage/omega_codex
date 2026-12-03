"""Pure domain layer for gr_l1 (zero outer or I/O dependencies).

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.domain.ports import ExactQuotientPort, TraceSink
from gr_l1.domain.result import DomainError, Err, Ok, Result

__all__ = [
    "DomainError",
    "Err",
    "ExactQuotientPort",
    "Ok",
    "Result",
    "TraceSink",
]

