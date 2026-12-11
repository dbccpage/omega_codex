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
from .obstruction_class import ObstructionClass
from .meta_skill_status import MetaSkillStatus
from .operad_base_model import OperadBaseModel
from .operad_operation import OperadOperation
from .operad_identity_operation import OperadIdentityOperation
from .operad_signature import OperadSignature

class Composition(OperadBaseModel):
    """Partial multi-ary composition entry: outer o_slot inner -> composite_id."""
    outer: StrictStr = Field(description="Outer operation skill_id")
    slot: StrictInt = Field(ge=0, description="0-indexed slot in outer operation where inner is plugged")
    inner: StrictStr = Field(description="Inner operation skill_id")
    composite_id: StrictStr = Field(description="Identifier for the resulting composite morphism")
    type_valid: StrictBool = Field(description="Whether output colour of inner matches slot colour of outer")
    source_colours: List[StrictStr] = Field(description="Combined source colours after substitution")
    target_colour: StrictStr = Field(description="Resulting target colour (matches outer target)")

