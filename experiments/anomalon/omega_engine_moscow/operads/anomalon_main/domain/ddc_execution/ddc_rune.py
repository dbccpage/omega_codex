from __future__ import annotations

import hashlib
import json
import warnings
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Sequence
from .errors import Refusal
from .ddc_step_support import (
    CANONICAL_RUNES,
    DDC_SHIM_DEPRECATED_REFUSAL,
    RUNE_SYNONYMS,
    emit_ddc_shim_deprecation_warning,
    normalize_rune,
    verify_ddc_candidate_laws,
    verify_merkle_chain,
)


class DdcRune(str, Enum):
    """The 8 canonical runes of the Discrete Deformation Calculus operational alphabet."""

    C = "C"
    R = "R"
    E = "E"
    I = "I"
    LAMBDA = "Λ"
    D = "D"
    M = "M"
    T = "T"
