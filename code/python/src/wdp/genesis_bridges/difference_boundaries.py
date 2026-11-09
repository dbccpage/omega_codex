"""Witnessed difference boundaries, distinction retention conditions C1..C4, and 16/1024 packet census.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Sequence

from ..core import Accepted, Outcome, RefusalCode, Refused


@dataclass(frozen=True)
class RetentionPacket:
    """Discrete retention packet (M, u, r, approx) over finite carrier."""
    u: tuple[int, int]  # u(0), u(1) in {0, 1}
    r_idle: tuple[int, int]  # r(0, idle), r(1, idle) in {0, 1}
    r_act: tuple[int, int]  # r(0, act), r(1, act) in {0, 1}
    readout: tuple[int, int]  # O(0), O(1) in {0, 1}
    equiv: tuple[tuple[int, int], tuple[int, int]]  # approx matrix


@dataclass(frozen=True)
class PacketCensusReport:
    """Census report across all 1024 candidate retention packets."""
    total_packets: int
    distinction_retaining_count: int
    symmetric_count: int


def evaluate_retention_conditions(packet: RetentionPacket) -> tuple[bool, bool, bool, bool]:
    """Evaluate 4-condition distinction retention criteria (C1, C2, C3, C4)."""
    # C1: write separation u(0) != u(1)
    c1 = (packet.u[0] != packet.u[1])

    # C2: idle-step retention: r(u(x), idle) == u(x)
    c2 = (packet.r_idle[packet.u[0]] == packet.u[0]) and (packet.r_idle[packet.u[1]] == packet.u[1])

    # C3: readout injectivity: O(m) != O(m') for m != m'
    c3 = (packet.readout[0] != packet.readout[1])

    # C4: discrete apartness identity: equiv is identity matrix [[1, 0], [0, 1]]
    c4 = (packet.equiv[0][0] == 1 and packet.equiv[0][1] == 0 and
          packet.equiv[1][0] == 0 and packet.equiv[1][1] == 1)

    return (c1, c2, c3, c4)


def classify_all_1024_packets() -> Outcome[PacketCensusReport]:
    """Classify the entire space of 1024 discrete 2-state retention packets."""
    # Space parameters:
    # u in {0,1}^2: 4 possibilities (2 satisfy u(0)!=u(1): (0,1) and (1,0))
    # r_idle in {0,1}^2: 4 possibilities (1 satisfies identity: (0,1))
    # r_act in {0,1}^2: 4 possibilities (any)
    # readout in {0,1}^2: 4 possibilities (2 satisfy O(0)!=O(1): (0,1) and (1,0))
    # Total packets: 4 * 4 * 4 * 4 = 256. If we consider equiv (4 possibilities: id, all-1, etc.) -> 256 * 4 = 1024!
    total = 0
    dist_retaining = 0
    symmetric = 0

    for u0 in (0, 1):
        for u1 in (0, 1):
            for ri0 in (0, 1):
                for ri1 in (0, 1):
                    for ra0 in (0, 1):
                        for ra1 in (0, 1):
                            for o0 in (0, 1):
                                for o1 in (0, 1):
                                    for eq_type in (0, 1, 2, 3):
                                        total += 1
                                        if eq_type == 0:
                                            eq = ((1, 0), (0, 1))  # identity
                                        elif eq_type == 1:
                                            eq = ((1, 1), (1, 1))  # all equal
                                        elif eq_type == 2:
                                            eq = ((1, 1), (0, 1))
                                        else:
                                            eq = ((1, 0), (1, 1))

                                        pkt = RetentionPacket(
                                            u=(u0, u1),
                                            r_idle=(ri0, ri1),
                                            r_act=(ra0, ra1),
                                            readout=(o0, o1),
                                            equiv=eq,
                                        )
                                        c1, c2, c3, c4 = evaluate_retention_conditions(pkt)
                                        if c1 and c2 and c3 and c4:
                                            dist_retaining += 1
                                            if (u0 == o0) and (ra0 != ra1):
                                                symmetric += 1

    return Accepted(PacketCensusReport(
        total_packets=total,
        distinction_retaining_count=dist_retaining,
        symmetric_count=symmetric,
    ))
