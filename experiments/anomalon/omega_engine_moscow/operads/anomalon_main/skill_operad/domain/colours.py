from __future__ import annotations

"""Colour Value Objects and Type Predicates.

AuthorityEffect: None.
"""
from dataclasses import dataclass
from typing import FrozenSet, Iterable, Sequence
from .errors import InvalidColourError
from .colours_support import ADMITTED_FINITE_COLOURS
from .colour import Colour
from .colour_signature import ColourSignature
