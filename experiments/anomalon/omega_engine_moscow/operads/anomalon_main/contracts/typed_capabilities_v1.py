from __future__ import annotations

"""Strict wire adapters; execution and admission remain separate host decisions."""
import hashlib
import json
from typing import Annotated, Literal, Union
from pydantic import BaseModel, ConfigDict, Field, TypeAdapter, model_validator
from ..domain.anti_skills.anti_skill_v2 import PredicateAtomV1, PredicateExpressionV1
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.capability_catalog_v1 import ResourceRefV1
from .typed_capabilities_v1_support import PROFILE
from .typed_capabilities_v1_support import SCHEMA
from .typed_capabilities_v1_support import ROOT
from .typed_capabilities_v1_support import Identifier
from .typed_capabilities_v1_support import Colour
from .typed_capabilities_v1_support import WireType
from .typed_capabilities_v1_support import Text
from .typed_capabilities_v1_support import canonical_bytes
from .typed_capabilities_v1_support import digest_bytes
from .strict_wire import StrictWire
from .repository_resource_wire_v1 import RepositoryResourceWireV1
from .resource_wire_v1 import ResourceWireV1
from .port_wire_v1 import PortWireV1
from .predicate_atom_wire_v1 import PredicateAtomWireV1
from .predicate_wire_v1 import PredicateWireV1
from .capability_wire_v1 import CapabilityWireV1
from .skill_wire_v1 import SkillWireV1
from .anti_skill_wire_v1 import AntiSkillWireV1
from .digested_lesson_wire_v1 import DigestedLessonWireV1
from .digested_guidance_wire_v1 import DigestedGuidanceWireV1
from .rule_wire_v1 import RuleWireV1
from .helpful_pattern_wire_v1 import HelpfulPatternWireV1
from .anti_pattern_wire_v1 import AntiPatternWireV1
from .antibody_wire_v1 import AntibodyWireV1
from .typed_capabilities_v1_typed_capability_v1_binding import TypedCapabilityV1
from .typed_capabilities_v1_adapter_binding import ADAPTER
from .typed_capabilities_v1_support import parse_typed_capability
from .typed_capabilities_v1_support import contract_json_schema
