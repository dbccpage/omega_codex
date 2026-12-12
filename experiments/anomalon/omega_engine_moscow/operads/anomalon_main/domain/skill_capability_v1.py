from __future__ import annotations
import hashlib
import json
import re
from dataclasses import dataclass, replace
from typing import Any, NoReturn
from .operad.colours import ADMITTED_FINITE_COLOURS
from .capability_catalog_v1_support import (
    AGENT_LICENSE_DIGEST_DOMAIN_V1,
    AUTHORITY_EFFECT_NONE,
    BOUND_EXECUTOR_V1,
    CATALOG_DIGEST_DOMAIN_V1,
    CATALOG_SCHEMA_V1,
    EXECUTOR_STATES_V1,
    OPERAD_COLOURS_V1,
    TRACKED_ENTRYPOINT_V1,
    TRACKED_INVENTORY_V1,
    UNBOUND_EXECUTOR_V1,
    _ID_RE,
    _SHA256_RE,
    _agent_from_wire,
    _canonical_json,
    _digest,
    _duplicate_refusing_object,
    _exact_keys,
    _executor_from_wire,
    _path,
    _refuse,
    _resource_from_wire,
    _skill_from_wire,
    _strings,
    _text,
    _validate_dependency_dag,
    compute_agent_license_digest,
    compute_catalog_digest,
    decode_capability_catalog,
    encode_capability_catalog,
    seal_capability_catalog,
)
from .executor_binding_v1 import ExecutorBindingV1
from .resource_ref_v1 import ResourceRefV1


@dataclass(frozen=True, slots=True)
class SkillCapabilityV1:
    skill_id: str
    name: str
    description: str
    source_path: str
    source_digest: str
    source_colours: tuple[str, ...]
    target_colour: str
    arity: int
    residual_effect: str
    invocation: str
    invocation_explicit: bool
    families: tuple[str, ...]
    declared_dependencies: tuple[str, ...]
    declared_triggers: tuple[str, ...]
    package_resources: tuple[ResourceRefV1, ...]
    executor: ExecutorBindingV1 = ExecutorBindingV1()
    equivariant: bool | None = None
    agent_scope: tuple[str, ...] = ()
    entrypoint_state: str = TRACKED_ENTRYPOINT_V1
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        from .executor_binding_v1 import ExecutorBindingV1
        from .resource_ref_v1 import ResourceRefV1

        _text(self.skill_id, "skill.skill_id", identifier=True)
        _text(self.name, f"{self.skill_id}.name", identifier=True)
        if self.name != self.skill_id:
            _refuse("NAME_ID_REFUSED", self.skill_id, "skill name must equal skill_id")
        _text(self.description, f"{self.skill_id}.description")
        _path(self.source_path, f"{self.skill_id}.source_path")
        _digest(self.source_digest, f"{self.skill_id}.source_digest")
        colours = _strings(
            self.source_colours, f"{self.skill_id}.source_colours", sorted_unique=False
        )
        if any((colour not in OPERAD_COLOURS_V1 for colour in colours)):
            _refuse("COLOUR_REFUSED", self.skill_id, "unknown source colour")
        if self.target_colour not in OPERAD_COLOURS_V1:
            _refuse("COLOUR_REFUSED", self.skill_id, "unknown target colour")
        if type(self.arity) is not int or self.arity != len(colours):
            _refuse("ARITY_REFUSED", self.skill_id, "arity must equal source-colour count")
        _text(self.residual_effect, f"{self.skill_id}.residual_effect")
        _text(self.invocation, f"{self.skill_id}.invocation")
        if type(self.invocation_explicit) is not bool:
            _refuse("BOOLEAN_REFUSED", self.skill_id, "invocation_explicit must be bool")
        _strings(self.families, f"{self.skill_id}.families", identifiers=True, allow_empty=False)
        _strings(
            self.declared_dependencies, f"{self.skill_id}.declared_dependencies", identifiers=True
        )
        _strings(self.declared_triggers, f"{self.skill_id}.declared_triggers")
        if type(self.package_resources) is not tuple:
            _refuse("RESOURCE_LIST_REFUSED", self.skill_id, "package_resources must be a tuple")
        if any((type(item) is not ResourceRefV1 for item in self.package_resources)):
            _refuse(
                "RESOURCE_TYPE_REFUSED",
                self.skill_id,
                "package_resources must contain exact ResourceRefV1 values",
            )
        if tuple((item.path for item in self.package_resources)) != tuple(
            sorted({item.path for item in self.package_resources})
        ):
            _refuse("RESOURCE_ORDER_REFUSED", self.skill_id, "resources must be sorted and unique")
        if type(self.executor) is not ExecutorBindingV1:
            _refuse("EXECUTOR_TYPE_REFUSED", self.skill_id, "executor binding has the wrong type")
        if self.equivariant is not None and type(self.equivariant) is not bool:
            _refuse("BOOLEAN_REFUSED", self.skill_id, "equivariant must be bool or null")
        _strings(self.agent_scope, f"{self.skill_id}.agent_scope")
        if self.entrypoint_state != TRACKED_ENTRYPOINT_V1:
            _refuse(
                "ENTRYPOINT_STATE_REFUSED", self.skill_id, "skill must be Git-tracked canonical"
            )
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            _refuse("AUTHORITY_REFUSED", self.skill_id, "authority_effect must be none")

    def to_wire(self) -> dict[str, object]:
        return {
            "agent_scope": list(self.agent_scope),
            "arity": self.arity,
            "authority_effect": self.authority_effect,
            "declared_dependencies": list(self.declared_dependencies),
            "declared_triggers": list(self.declared_triggers),
            "description": self.description,
            "entrypoint_state": self.entrypoint_state,
            "equivariant": self.equivariant,
            "executor": self.executor.to_wire(),
            "families": list(self.families),
            "invocation": self.invocation,
            "invocation_explicit": self.invocation_explicit,
            "name": self.name,
            "package_resources": [item.to_wire() for item in self.package_resources],
            "residual_effect": self.residual_effect,
            "skill_id": self.skill_id,
            "source_colours": list(self.source_colours),
            "source_digest": self.source_digest,
            "source_path": self.source_path,
            "target_colour": self.target_colour,
        }
