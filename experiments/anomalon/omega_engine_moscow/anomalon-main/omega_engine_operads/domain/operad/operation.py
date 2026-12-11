from __future__ import annotations

"""
Operation Value Objects and Invariants for Coloured Operads.
============================================================

AuthorityEffect: None.
"""
from dataclasses import dataclass
from typing import Sequence
from .colours import Colour, ColourSignature
from .errors import ArityMismatchError
from .operation_id import OperationId
from .operation_signature import OperationSignature
