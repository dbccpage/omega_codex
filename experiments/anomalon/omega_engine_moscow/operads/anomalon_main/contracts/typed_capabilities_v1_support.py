from __future__ import annotations

import hashlib
import json
from typing import Annotated, Literal, Union
from pydantic import BaseModel, ConfigDict, Field, TypeAdapter, model_validator
from ..domain.anti_skills.anti_skill_v2 import PredicateAtomV1, PredicateExpressionV1
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.capability_catalog_v1 import ResourceRefV1

PROFILE = "oewas.sorted-ascii-json.v1"
SCHEMA = "oewas.typed-capability.v1"
ROOT = "omega_engine_operads/catalog/contracts/v1"
Identifier = Annotated[str, Field(pattern="^[a-z][a-z0-9-]{0,63}$")]
Colour = Literal[
    "Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt", "State"
]
WireType = Literal["anti_skill_subject", "anti_skill_hits", "typed_audit_receipt", "code_text"]
Text = Annotated[str, Field(min_length=1, max_length=4096)]


def canonical_bytes(value: object) -> bytes:
    """A named repository profile, deliberately not an RFC 8785 claim."""
    return (
        json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
        + "\n"
    ).encode("ascii")


def digest_bytes(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def parse_typed_capability(
    raw: bytes,
) -> (
    SkillWireV1
    | AntiSkillWireV1
    | RuleWireV1
    | HelpfulPatternWireV1
    | AntiPatternWireV1
    | AntibodyWireV1
):
    from .typed_capabilities_v1_adapter_binding import ADAPTER

    if type(raw) is not bytes or not 0 < len(raw) <= 131072 or raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError("bounded BOM-free UTF-8 contract bytes required")
    decoded = loads_strict_json(raw.decode("utf-8"))
    if canonical_bytes(decoded) != raw:
        raise ValueError("contract does not use " + PROFILE)
    return ADAPTER.validate_json(raw, strict=True)


def contract_json_schema() -> dict:
    from .typed_capabilities_v1_adapter_binding import ADAPTER

    return ADAPTER.json_schema()


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .anti_pattern_wire_v1 import AntiPatternWireV1
    from .anti_skill_wire_v1 import AntiSkillWireV1
    from .antibody_wire_v1 import AntibodyWireV1
    from .helpful_pattern_wire_v1 import HelpfulPatternWireV1
    from .rule_wire_v1 import RuleWireV1
    from .skill_wire_v1 import SkillWireV1
