from __future__ import annotations

import hashlib
import json
from typing import Annotated, Literal, Union
from pydantic import BaseModel, ConfigDict, Field, TypeAdapter, model_validator
from ..domain.anti_skills.anti_skill_v2 import PredicateAtomV1, PredicateExpressionV1
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.capability_catalog_v1 import ResourceRefV1
from .typed_capabilities_v1_support import (
    Colour,
    Identifier,
    PROFILE,
    ROOT,
    SCHEMA,
    Text,
    WireType,
    canonical_bytes,
    contract_json_schema,
    digest_bytes,
    parse_typed_capability,
)
from .repository_resource_wire_v1 import RepositoryResourceWireV1


class ResourceWireV1(RepositoryResourceWireV1):
    @model_validator(mode="after")
    def canonical_resource(self):
        if not self.path.startswith(ROOT + "/"):
            raise ValueError("resource must remain inside canonical contracts/v1")
        return self
