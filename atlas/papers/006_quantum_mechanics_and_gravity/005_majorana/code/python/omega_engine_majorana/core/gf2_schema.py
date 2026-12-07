# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Literal


GF2Bit = Literal[0, 1]
TerminalStatus = Literal[
    "Exact",
    "ClosedResidual",
    "OpenObstruction",
    "RepresentationInvalid",
]


def mod2(value: int) -> int:
    return int(value) & 1


def normalize_vector(vector: list[int]) -> list[int]:
    return [mod2(x) for x in vector]


def normalize_matrix(matrix: list[list[int]]) -> list[list[int]]:
    return [[mod2(x) for x in row] for row in matrix]


from omega_engine_majorana.carriers.parity_carrier import MajoranaParityCarrier
