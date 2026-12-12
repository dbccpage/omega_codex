"""Read-only skill source boundary; implementations own discovery and decoding."""

from os import PathLike
from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from ..skill_source_error import SkillSourceError


class SkillSourcePort(Protocol):
    def read_text(
        self, path: PathLike[str], encoding: str = "utf-8"
    ) -> Result[str, SkillSourceError]: ...
    def discover(
        self, root: PathLike[str], pattern: str = "SKILL.md", *, recursive: bool = True
    ) -> Result[tuple[PathLike[str], ...], SkillSourceError]: ...
