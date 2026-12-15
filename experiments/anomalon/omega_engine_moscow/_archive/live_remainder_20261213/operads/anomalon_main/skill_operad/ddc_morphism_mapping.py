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
class DdcMorphismMapping:
    """Operadic morphism representation corresponding to a DDC transition."""

    step_index: int
    letter: str
    source_colors: tuple[str, ...]
    target_color: str
    op_name: str
    op_id: str
    residual_effect: str
    colored_op: ColoredOp
