from __future__ import annotations

import json
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Annotated, Any, ClassVar, Dict, List, Literal, Optional, Union

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictBool,
    StrictFloat,
    StrictInt,
    StrictStr,
    field_validator,
    model_validator,
)
from .authority_effect import AuthorityEffect
from .operad_colour import OperadColour
from .residual_effect_kind import ResidualEffectKind

class ObstructionClass(str, Enum):
    """Known obstruction classes for registered operands."""
    EXACT_REPAIR = "ExactRepair"
    CLOSED_RESIDUAL = "ClosedResidual"
    OPEN_OBSTRUCTION = "OpenObstruction"

