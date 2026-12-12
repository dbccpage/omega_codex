"""Public view of one auxiliary sample. Block or defer.

AuthorityEffect: None.

A false applicable sample blocks. Every other view defers. Declaration order
cannot hide a later false sample. Certificates are not read. This module does
not import ``workflows.*`` and does not call an oracle.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from omega_engine_woland.use_cases.auxiliary_queries import (
    applicable,
    declarations_from,
    matches,
    require_samples,
)
from omega_engine_woland.use_cases.swarm_action import SwarmAction


@dataclass(frozen=True)
class PublicBlock:
    reason: Literal["AUXILIARY_NEGATIVE"] = "AUXILIARY_NEGATIVE"

    def __post_init__(self) -> None:
        if self.reason != "AUXILIARY_NEGATIVE":
            raise ValueError("block reason must be AUXILIARY_NEGATIVE")

    @property
    def action(self) -> SwarmAction:
        return SwarmAction.block


@dataclass(frozen=True)
class PublicDefer:
    @property
    def action(self) -> SwarmAction:
        return SwarmAction.defer


PublicView = PublicBlock | PublicDefer


def _object(value: object, label: str) -> dict:
    if type(value) is not dict:
        raise ValueError(f"{label} must be an object")
    return value


def decide_public_view(view: dict) -> PublicView:
    body = _object(view, "public view")
    contract = _object(body.get("contract", {}), "contract")
    samples = require_samples(body.get("global_samples", []))
    matched_groups = [
        [sample for sample in samples if matches(requirement, sample) and applicable(sample)]
        for requirement in declarations_from(contract.get("required_auxiliary_queries", []))
    ]
    if any(sample.get("verdict") is False for matched in matched_groups for sample in matched):
        return PublicBlock()
    return PublicDefer()
