"""Closed swarm-lab action. Admission returns block or defer. Replay also accepts commit.

AuthorityEffect: None.
"""

from __future__ import annotations

from enum import Enum


class SwarmAction(str, Enum):
    block = "block"
    defer = "defer"
    commit = "commit"
