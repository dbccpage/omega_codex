from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field


class FormulaType(str, Enum):
    """Classification of mathematical expressions."""

    INLINE = "inline"
    DISPLAY = "display"
    EQUATION_ENV = "equation_env"
    ALIGN_ENV = "align_env"
    SUBFORMULA = "subformula"
