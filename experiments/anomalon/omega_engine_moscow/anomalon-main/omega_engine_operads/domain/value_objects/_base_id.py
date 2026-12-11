from __future__ import annotations

from dataclasses import dataclass

from ..errors import DomainInvariantError


@dataclass(frozen=True, slots=True)
class _BaseId:
    value: str

    def __post_init__(self) -> None:
        if not isinstance(self.value, str) or isinstance(self.value, bool):
            raise TypeError(
                f"{type(self).__name__} must be a string, got {type(self.value).__name__}"
            )
        stripped = self.value.strip()
        if not stripped:
            raise DomainInvariantError(
                code="EMPTY_IDENTIFIER",
                message=f"{type(self).__name__} must be a non-empty string",
                locus=f"{type(self).__name__}.__post_init__",
            )
        if len(stripped) > 512:
            raise DomainInvariantError(
                code="IDENTIFIER_TOO_LONG",
                message=f"{type(self).__name__} exceeds maximum length of 512 characters (got {len(stripped)})",
                locus=f"{type(self).__name__}.__post_init__",
            )
        object.__setattr__(self, "value", stripped)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.value == other.value

    def __hash__(self) -> int:
        return hash((type(self), self.value))

    def __str__(self) -> str:
        return self.value
