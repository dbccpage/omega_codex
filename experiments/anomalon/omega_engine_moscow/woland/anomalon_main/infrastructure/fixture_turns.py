"""Canned seat replies for adversary bouts that reach Act III without a live provider.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Mapping

from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnReplyV1


class FixtureAgentTurnAdapter:
    """Answers a bounded set of (scene_id, seat_id) pairs from caller-supplied replies."""

    def __init__(self, canned_replies: Mapping[tuple[str, str], SeatTurnReplyV1]) -> None:
        self.canned_replies = dict(canned_replies)

    def reply_for(self, scene_id: str, seat_id: str) -> SeatTurnReplyV1:
        key = (scene_id, seat_id)
        if key not in self.canned_replies:
            raise KeyError(f"FIXTURE_SEAT_REPLY_MISSING:{scene_id}:{seat_id}")
        return self.canned_replies[key]


__all__ = ["FixtureAgentTurnAdapter"]
