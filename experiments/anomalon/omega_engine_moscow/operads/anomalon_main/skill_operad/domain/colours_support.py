from __future__ import annotations

from dataclasses import dataclass
from typing import FrozenSet, Iterable, Sequence
from .errors import InvalidColourError

ADMITTED_FINITE_COLOURS: FrozenSet[str] = frozenset(
    {"Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt", "State"}
)
