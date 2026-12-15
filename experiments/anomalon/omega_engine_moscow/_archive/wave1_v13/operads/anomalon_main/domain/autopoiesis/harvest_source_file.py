from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Iterator, Mapping, Protocol, Sequence
from .entities import HarvestSnapshot, MinedAntibody, MinedSkillProposal


@dataclass(frozen=True)
class HarvestSourceFile:
    relative_path: str
    file_type: str
    content: bytes
