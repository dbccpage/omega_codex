from __future__ import annotations

"Hash-chained DDC trace emission with explicit residual semantics.\n\n**AuthorityEffect:** None. A trace records what a runner did. It is not\nevidence that the runner was right, and no tape here discharges a residual.\n\nCanonical Discrete Deformation Calculus (DDC) 8-letter operational alphabet:\n    A_DDC = {E, R, C, I, Λ, D, M, T}\nunder the Nine-Layer CODA Stack invariants.\n"
import enum
import hashlib
import json
import math
import re
import tempfile
import uuid
from datetime import datetime, timezone
from pathlib import Path
from types import MappingProxyType, TracebackType
from typing import Any
from typing_extensions import Self
from .ddc_trace_logger_support import _EXPORTS as __all__
from .ddc_letter import DdcLetter
from .ddc_dialect import DdcDialect
from .ddc_tape_validation_error import DDCTapeValidationError
from .ddc_tape_dfa import DDCTapeDFA
from .ddc_trace_logger_dda_letter_binding import DdaLetter
from .ddc_trace_logger_dda_dialect_binding import DdaDialect
from .ddc_trace_logger_dda_tape_validation_error_binding import DDATapeValidationError
from .ddc_trace_logger_dda_tape_dfa_binding import DDATapeDFA
from .ddc_trace_logger_support import _get_default_trace_dir
from .ddc_trace_logger_support import _step_hash
from .ddc_trace_logger_support import _default_effect
from .trace_logger import TraceLogger
