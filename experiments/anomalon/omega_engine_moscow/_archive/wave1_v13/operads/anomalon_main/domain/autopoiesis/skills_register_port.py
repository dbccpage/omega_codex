from __future__ import annotations

from typing import Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from .autopoiesis_error import AutopoiesisError
from .mined_skill_proposal import MinedSkillProposal


class SkillsRegisterPort(Protocol):
    def load_proposed_skills(self) -> Result[Sequence[str], AutopoiesisError]: ...
    def append_skill_proposals(
        self, proposals: Sequence[MinedSkillProposal]
    ) -> Result[int, AutopoiesisError]: ...
