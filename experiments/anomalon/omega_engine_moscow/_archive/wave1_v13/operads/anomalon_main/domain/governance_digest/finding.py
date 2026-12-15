"""Finding record for governance digest and apply.

AuthorityEffect: None. Assessment record.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Finding:
    finding_id: str
    disposition: str
    corpus: str
    source_paths: tuple[str, ...]
    target_path: str
    target_section: str
    reason: str
    evidence: tuple[tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        # Defensively convert collections (Gap 2)
        object.__setattr__(self, "source_paths", tuple(str(x) for x in self.source_paths))
        converted_evidence: list[tuple[str, str]] = []
        for item in self.evidence:
            if not isinstance(item, (tuple, list)) or len(item) != 2:
                raise ValueError(f"Each evidence item must be a (name, value) pair, got {item!r}")
            converted_evidence.append((str(item[0]), str(item[1])))
        object.__setattr__(self, "evidence", tuple(converted_evidence))

        for name, val in (
            ("finding_id", self.finding_id),
            ("disposition", self.disposition),
            ("corpus", self.corpus),
            ("reason", self.reason),
        ):
            if not isinstance(val, str) or not val:
                raise ValueError(f"Finding {name} must be a non-empty string, got {val!r}")

        if not isinstance(self.target_path, str):
            raise TypeError(f"target_path must be a string, got {type(self.target_path).__name__}")
        if not isinstance(self.target_section, str):
            raise TypeError(f"target_section must be a string, got {type(self.target_section).__name__}")
