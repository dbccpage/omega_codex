"""
AutoP Algebraic Formal Syntax Limits.

Strictly blocks parsing unverified arbitrary limits evaluating via unknown parameters (l2, etc).
"""

from dataclasses import dataclass
from enum import Enum
from typing import List


class FunctionalKind(Enum):
    PHI1 = "Phi1"
    XI = "Xi"


@dataclass(frozen=True)
class EdgeCochain:
    name: str


@dataclass(frozen=True)
class Phi1Functional:
    cochain: EdgeCochain

    def eval(self, values: List[float]) -> float:
        return sum(abs(x) for x in values)


@dataclass(frozen=True)
class XiFunctional:
    raw: EdgeCochain
    canonical: EdgeCochain


AutoPFunctional = Phi1Functional | XiFunctional

FORBIDDEN_TOKENS = {
    "l2",
    "linf",
    "norm",
    "metric",
    "score",
    "reward",
    "energy",
    "loss",
    "cost",
}


def validate_autop_source(src: str) -> None:
    """
    Validates AutoP scripts ensuring execution logic syntactically inherently
    forbids unproven definitions mathematically blocked in Paper 002 constraints.
    """
    lowered = src.lower()
    for tok in FORBIDDEN_TOKENS:
        if tok in lowered:
            raise ValueError(f"Forbidden AutoP token: {tok}")

    allowed = ("phi1(", "xi(")
    if "functional" in lowered and not any(a in lowered for a in allowed):
        raise ValueError("Only phi1(...) and xi(...) are lawful functionals")
