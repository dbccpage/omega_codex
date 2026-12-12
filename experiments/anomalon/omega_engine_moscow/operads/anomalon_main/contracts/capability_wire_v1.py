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
from .port_wire_v1 import PortWireV1
from .resource_wire_v1 import ResourceWireV1
from .strict_wire import StrictWire


class CapabilityWireV1(StrictWire):
    schema_version: Literal["oewas.typed-capability.v1"]
    skill_id: Identifier
    description: Annotated[str, Field(min_length=1, max_length=1024)]
    inputs: Annotated[tuple[PortWireV1, ...], Field(min_length=1, max_length=8)]
    output: PortWireV1
    instruction: ResourceWireV1
    dependencies: Annotated[tuple[Identifier, ...], Field(max_length=8)]
    effects: tuple[Literal["read_subject", "emit_finding"], ...]
    authority_effect: Literal["None"]
    admission: Literal["Unadmitted"]

    @model_validator(mode="after")
    def normalized_contract(self):
        if self.description != self.description.strip():
            raise ValueError("description must be normalized")
        if len({p.name for p in self.inputs}) != len(self.inputs):
            raise ValueError("input names must be unique")
        if self.dependencies != tuple(sorted(set(self.dependencies))):
            raise ValueError("dependencies must be sorted and unique")
        if self.effects != ("read_subject", "emit_finding"):
            raise ValueError("this version permits only read_subject then emit_finding")
        return self
