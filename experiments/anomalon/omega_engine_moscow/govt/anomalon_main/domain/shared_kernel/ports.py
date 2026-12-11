"""Shared Kernel Governance Unit of Work Port.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Protocol


class IGovernanceUnitOfWork(Protocol):
    """Port for transactional unit of work management."""

    def begin(self) -> None:
        ...

    def commit(self) -> None:
        ...

    def rollback(self) -> None:
        ...

    @property
    def connection(self) -> Any:
        ...
