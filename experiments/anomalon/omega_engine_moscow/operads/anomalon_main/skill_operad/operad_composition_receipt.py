from __future__ import annotations
from datetime import datetime, timezone
import hashlib
import json
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

try:
    from .coloured_operad import Colour, ColouredOperad, Operation
    from .coloured_operad import EMPTY, ColoredOp, Residual
except (ImportError, ValueError):
    from coloured_operad import Colour, ColouredOperad, Operation
    from coloured_operad import EMPTY, ColoredOp, Residual
from .ddc_operad_parser_support import (
    DDC_CANONICAL_LETTERS,
    LETTER_SYNONYMS,
    OPERAD_MAPPING_DEFAULTS,
    SORT_AUDIT,
    SORT_CODE,
    SORT_CONTRACT,
    SORT_LEDGER,
    SORT_PAPER,
    SORT_PROOF,
    SORT_RECEIPT,
    SORT_STATE,
    _canonical_fraction,
    _format_fraction,
    _normalize_letter,
)


@dataclass(frozen=True)
class OperadCompositionReceipt:
    """Cryptographic audit receipt certifying DDC tape parsing into an operadic composition."""

    tape_path: str
    run_id: str
    step_count: int
    tape_str: str
    hash_chain_valid: bool
    ddc_laws_valid: bool
    law_violations: tuple[str, ...]
    initial_phi1: str | None
    initial_gamma2: str | None
    terminal_phi1: str | None
    terminal_gamma2: str | None
    initial_residual: str | None
    terminal_residual: str | None
    residual_delta: str | None
    residual_effect: str
    morphism_count: int
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": self.authority_effect,
            "ddc_laws_valid": self.ddc_laws_valid,
            "hash_chain_valid": self.hash_chain_valid,
            "initial_gamma2": self.initial_gamma2,
            "initial_phi1": self.initial_phi1,
            "initial_residual": self.initial_residual,
            "law_violations": list(self.law_violations),
            "morphism_count": self.morphism_count,
            "residual_delta": self.residual_delta,
            "residual_effect": self.residual_effect,
            "run_id": self.run_id,
            "step_count": self.step_count,
            "tape_path": self.tape_path,
            "tape_str": self.tape_str,
            "terminal_gamma2": self.terminal_gamma2,
            "terminal_phi1": self.terminal_phi1,
            "terminal_residual": self.terminal_residual,
        }
