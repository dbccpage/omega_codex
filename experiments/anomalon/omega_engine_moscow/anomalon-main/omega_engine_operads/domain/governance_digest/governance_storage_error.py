"""Expected text-storage failure, including whether a replacement happened."""

from ..domain_error import DomainError


class GovernanceStorageError(DomainError):
    def __init__(self, code: str, message: str, *, path: str = "", applied: bool = False) -> None:
        super().__init__(code, message)
        self.path = path
        self.applied = applied
