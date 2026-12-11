from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from typing import Any
import yaml
from .lossless_skill_parser_support import FENCE, parse_bytes, parse_path, round_trips


@dataclass(frozen=True, slots=True)
class SkillBytePartition:
    """The named byte partition of one skill document.

    Not a YAML AST and not a host mirror. Newlines stay as they arrived.
    """

    open_fence: bytes
    frontmatter: bytes
    close_fence: bytes
    body: bytes

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, SkillBytePartition)
        return (
            self.open_fence == other.open_fence
            and self.frontmatter == other.frontmatter
            and (self.close_fence == other.close_fence)
            and (self.body == other.body)
        )

    def __hash__(self) -> int:
        return hash((type(self), self.open_fence, self.frontmatter, self.close_fence, self.body))

    def render(self) -> bytes:
        """Concatenate the four spans. No decoding and no newline rewrite."""
        return self.open_fence + self.frontmatter + self.close_fence + self.body

    @classmethod
    def from_bytes(cls, raw: bytes) -> SkillBytePartition:
        """Partition accepted bytes. Refuse a split that does not render back."""
        from .lossless_parse_error import LosslessParseError

        document = parse_bytes(raw)
        partition = cls(
            open_fence=document.open_fence,
            frontmatter=document.frontmatter,
            close_fence=document.close_fence,
            body=document.body,
        )
        rendered = partition.render()
        if rendered != raw:
            raise LosslessParseError(
                "PARTITION_NOT_LOSSLESS", "partition render differs from the accepted input"
            )
        return partition

    @classmethod
    def from_path(cls, path: Path) -> SkillBytePartition:
        """Partition a file read in binary so text mode cannot rewrite newlines."""
        from .lossless_parse_error import LosslessParseError

        target = Path(path)
        if not target.is_file():
            raise LosslessParseError("MISSING", f"skill document is missing: {target}")
        return cls.from_bytes(target.read_bytes())
