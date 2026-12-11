"""Proposal record for governance digest and apply.

AuthorityEffect: None. Proposed edit plan; authorization remains a separate decision.
"""

from __future__ import annotations

from dataclasses import dataclass

from .constants import validate_sha256
from .edit_locator import EditLocator


@dataclass(frozen=True)
class Proposal:
    proposal_id: str
    repair_id: str
    target_path: str
    target_section: str
    edit_kind: str
    expected_target_hash: str
    replacement_text: str
    evidence_ids: tuple[str, ...]
    locator: EditLocator
    pattern_ids: tuple[str, ...]

    def __post_init__(self) -> None:
        # Defensively convert collection fields (Gap 2)
        object.__setattr__(self, "evidence_ids", tuple(str(x) for x in self.evidence_ids))
        object.__setattr__(self, "pattern_ids", tuple(str(x) for x in self.pattern_ids))

        # Validate non-empty string fields
        for name, val in (
            ("proposal_id", self.proposal_id),
            ("repair_id", self.repair_id),
            ("target_path", self.target_path),
            ("edit_kind", self.edit_kind),
        ):
            if not isinstance(val, str) or not val:
                raise ValueError(f"Proposal {name} must be a non-empty string, got {val!r}")

        if not isinstance(self.target_section, str):
            raise TypeError(f"target_section must be a string, got {type(self.target_section).__name__}")

        if not isinstance(self.locator, EditLocator):
            raise TypeError(f"locator must be an EditLocator, got {type(self.locator).__name__}")

        if not isinstance(self.replacement_text, str):
            raise TypeError(
                f"replacement_text must be a string, got {type(self.replacement_text).__name__}"
            )

        # Digest syntax validation (Gap 4)
        validate_sha256(self.expected_target_hash, "expected_target_hash")
