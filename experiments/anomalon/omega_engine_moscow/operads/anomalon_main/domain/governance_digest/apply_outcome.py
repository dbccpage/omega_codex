"""ApplyOutcome record for governance digest and apply.

AuthorityEffect: None. Application outcome record.
"""

from __future__ import annotations

from dataclasses import dataclass

from .constants import KNOWN_OUTCOME_STATUSES, is_valid_sha256


@dataclass(frozen=True)
class ApplyOutcome:
    proposal_id: str
    status: str
    reason: str
    before_hash: str
    after_hash: str
    mirrors: tuple[tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        # Defensively convert collection fields (Gap 2)
        converted_mirrors: list[tuple[str, str]] = []
        for item in self.mirrors:
            if not isinstance(item, (tuple, list)) or len(item) != 2:
                raise ValueError(f"Each mirror entry must be a (host, result) pair, got {item!r}")
            converted_mirrors.append((str(item[0]), str(item[1])))
        object.__setattr__(self, "mirrors", tuple(converted_mirrors))

        if not isinstance(self.proposal_id, str) or not self.proposal_id:
            raise ValueError(f"proposal_id must be a non-empty string, got {self.proposal_id!r}")

        if not isinstance(self.reason, str):
            raise TypeError(f"reason must be a string, got {type(self.reason).__name__}")

        if self.status not in KNOWN_OUTCOME_STATUSES:
            raise ValueError(
                f"Invalid outcome status: {self.status!r}. Must be one of {sorted(KNOWN_OUTCOME_STATUSES)}"
            )

        # Mirror consistency invariant (Gap 4)
        has_failed_mirror = any(result == "failed" for _, result in self.mirrors)
        if self.status == "applied" and has_failed_mirror:
            raise ValueError(
                "ApplyOutcome with status 'applied' cannot contain failed mirror outcomes"
            )
        if self.status == "partial" and not has_failed_mirror:
            raise ValueError(
                "ApplyOutcome with status 'partial' requires at least one failed mirror outcome"
            )

        # Digest syntax validation (Gap 4) - may be empty string when target was unread/missing
        if self.before_hash != "" and not is_valid_sha256(self.before_hash):
            raise ValueError(
                f"before_hash must be empty or a valid 64-character hex SHA-256 digest, got {self.before_hash!r}"
            )
        if self.after_hash != "" and not is_valid_sha256(self.after_hash):
            raise ValueError(
                f"after_hash must be empty or a valid 64-character hex SHA-256 digest, got {self.after_hash!r}"
            )
