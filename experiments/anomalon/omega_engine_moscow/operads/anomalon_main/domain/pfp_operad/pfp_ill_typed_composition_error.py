"""Raised when partial composition f circle_i g violates color/type matching."""
from __future__ import annotations
from .pfp_operad_error import OperadError

class IllTypedCompositionError(OperadError):
    """Raised when partial composition f circle_i g violates color/type matching."""
