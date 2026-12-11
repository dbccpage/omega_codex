"""Woland port checks for specialization, the offline seam, canonical terms, and the host sandbox.

AuthorityEffect: None.
authorized_by: None.
GenesisEffect: None.

Terms: This module holds_on
experiments/anomalon/woland/contracts.py,
experiments/anomalon/operating_system/contracts.py,
experiments/anomalon/pfp/contracts.py,
experiments/anomalon/WOLAND_RETINUE_V01_OUTLINE.md,
experiments/pfp/ops/adversary/domain/specialization.py,
code/rust/protocol/sandbox/windows.rs, and
code/rust/protocol/sandbox/posix.rs.
It supplies_terms a narrowing-only SwarmSpecializationV1 check, an offline
RuntimeRefusalV1 seam, a canonical term that refuses float and refuses bool
where an int is required, and a host sandbox result of IsolationUnavailable.
A Receipt here is the sha256 of canonical bytes after those checks. It is not
an authority grant. authorized_by stays None.

What this supports: subset checks on child ports and routing terminals, an
exact int max_rounds from 1 through 10, paid-dispatch off when
max_cost_microusd is 0, float and bool-as-int refusal, and a fail-closed
sandbox result on this host.
What it does not support: a network dispatch, a spawned child process, or a
successful isolation value.
Narrowest defensible claim: on these Terms, the checks below refuse widening,
float, bool-for-int, and any sandbox result other than IsolationUnavailable.
Next test needed: load this module with py -3.12 and exercise widening, bool,
float, paid cost 0, and sandbox_result.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Literal

AUTHORITY_EFFECT: Literal["None"] = "None"
AUTHORIZED_BY: None = None
CANONICAL_PROFILE: Literal["omega-canonical-v1"] = "omega-canonical-v1"

WOLAND_ANCESTOR = "omega.woland.swarm.v1"
WOLAND_BASE_ID = "woland.base"
BASE_ID = WOLAND_BASE_ID
WOLAND_SKILL = "/woland"
ACTS: tuple[str, ...] = ("I", "II", "III", "IV", "V", "VI", "VII")

TERMS: dict[str, object] = {
    "holds_on": (
        "experiments/anomalon/woland/contracts.py",
        "experiments/anomalon/operating_system/contracts.py",
        "experiments/anomalon/pfp/contracts.py",
        "experiments/anomalon/WOLAND_RETINUE_V01_OUTLINE.md",
        "experiments/pfp/ops/adversary/domain/specialization.py",
        "code/rust/protocol/sandbox/windows.rs",
        "code/rust/protocol/sandbox/posix.rs",
    ),
    "supplies_terms": (
        "SwarmSpecializationV1 narrowing",
        "RuntimeRefusalV1 offline seam",
        "canonical term float and bool-as-int refusal",
        "IsolationUnavailable sandbox result",
    ),
    "Receipt": "sha256 of canonical bytes; AuthorityEffect None; authorized_by None",
}

_IDENTIFIER_RE = re.compile(r"^[a-z][a-z0-9_.-]*\Z")
_SKILL_RE = re.compile(r"^/[a-z0-9]+(-[a-z0-9]+)*\Z")

WINDOWS_ISOLATION_REFUSAL = (
    "Windows security isolation (restricted token/AppContainer, filesystem ACL, "
    "handle, and network policy) is not implemented; Job Objects alone do not "
    "isolate untrusted code from host user authority"
)
POSIX_ISOLATION_REFUSAL = "POSIX resource and process isolation is not implemented"

DispatchPhase = Literal["PRE_DISPATCH_REFUSED", "POST_DISPATCH_UNKNOWN"]
_DISPATCH_PHASES: frozenset[str] = frozenset(
    {"PRE_DISPATCH_REFUSED", "POST_DISPATCH_UNKNOWN"}
)


class CanonicalTermError(ValueError):
    """Refusal from the canonical-term check. AuthorityEffect: None."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


class SpecializationError(ValueError):
    """A specialization missed a structural or narrowing clause."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


def _spec_require(condition: bool, code: str, message: str) -> None:
    if not condition:
        raise SpecializationError(code, message)


class PortName(str, Enum):
    """Closed 11 estate ports. Values match the snake_case wire names."""

    WOLAND_RUNTIME = "woland_runtime"
    NATIVE_BOUT = "native_bout"
    SEAT_TRANSPORT = "seat_transport"
    SGT_EMISSION = "sgt_emission"
    IMMUNE_ANTIBODIES = "immune_antibodies"
    OEOP_LEARNING = "oeop_learning"
    OEOP_ANTI_SKILL = "oeop_anti_skill"
    PROMPT_GENEALOGY = "prompt_genealogy"
    CODA_EVALUATION = "coda_evaluation"
    LGGR_GLUING = "lggr_gluing"
    ENVELOPE_STORE = "envelope_store"


class RoutingTerminal(str, Enum):
    """Closed 7 routing terminals."""

    CHECK_PASSED = "CheckPassed"
    REQUIRES_LIFT = "RequiresLift"
    REPAIR = "Repair"
    REFUSAL = "Refusal"
    NO_RULE = "NoRule"
    BUDGET_UNKNOWN = "BudgetUnknown"
    REFUSED = "Refused"


def _reject_float(value: object, path: str) -> None:
    if type(value) is not float:
        return
    if math.isnan(value) or math.isinf(value):
        detail = f"non-finite float is refused at {path}"
    else:
        detail = f"float is refused at {path}"
    raise CanonicalTermError("CANONICAL_FLOAT_REFUSED", detail)


def _check_canonical(
    value: object,
    *,
    expect: str | None,
    int_fields: frozenset[str] | None,
    path: str,
) -> str:
    """Return the term kind. Refuse float everywhere and bool where int is required."""
    _reject_float(value, path)
    if expect == "int":
        if type(value) is bool:
            raise CanonicalTermError(
                "CANONICAL_BOOL_WHERE_INT_REFUSED",
                f"bool where an int is required at {path}",
            )
        if type(value) is not int:
            raise CanonicalTermError(
                "CANONICAL_INT_REFUSED",
                f"exact int required at {path}",
            )
        return "int"
    if value is None:
        kind = "null"
    elif type(value) is bool:
        kind = "bool"
    elif type(value) is int:
        kind = "int"
    elif type(value) is str:
        kind = "string"
    elif type(value) is Fraction:
        if type(value.numerator) is not int or type(value.denominator) is not int:
            raise CanonicalTermError(
                "CANONICAL_INT_REFUSED",
                f"fraction numerator and denominator must be exact ints at {path}",
            )
        kind = "fraction"
    elif type(value) is list:
        for index, item in enumerate(value):
            _check_canonical(
                item,
                expect=None,
                int_fields=int_fields,
                path=f"{path}[{index}]",
            )
        kind = "list"
    elif type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                raise CanonicalTermError(
                    "CANONICAL_KEY_REFUSED",
                    f"mapping key must be exact str at {path}",
                )
            child_expect = (
                "int" if int_fields is not None and key in int_fields else None
            )
            _check_canonical(
                item,
                expect=child_expect,
                int_fields=int_fields,
                path=f"{path}.{key}",
            )
        kind = "mapping"
    else:
        raise CanonicalTermError(
            "CANONICAL_TYPE_REFUSED",
            f"unsupported type {type(value).__name__} at {path}",
        )
    if expect is not None and kind != expect:
        if expect == "int" and kind == "bool":
            raise CanonicalTermError(
                "CANONICAL_BOOL_WHERE_INT_REFUSED",
                f"bool where an int is required at {path}",
            )
        raise CanonicalTermError(
            "CANONICAL_KIND_REFUSED",
            f"expected {expect} at {path}, found {kind}",
        )
    return kind


def _to_wire(value: object) -> list[object]:
    if value is None:
        return [CANONICAL_PROFILE, "null", None]
    if type(value) is bool:
        return [CANONICAL_PROFILE, "bool", value]
    if type(value) is int:
        return [CANONICAL_PROFILE, "int", str(value)]
    if type(value) is str:
        return [CANONICAL_PROFILE, "string", value]
    if type(value) is Fraction:
        return [
            CANONICAL_PROFILE,
            "list",
            [
                [CANONICAL_PROFILE, "string", "fraction"],
                [CANONICAL_PROFILE, "int", str(value.numerator)],
                [CANONICAL_PROFILE, "int", str(value.denominator)],
            ],
        ]
    if type(value) is list:
        return [CANONICAL_PROFILE, "list", [_to_wire(item) for item in value]]
    if type(value) is dict:
        body: list[object] = [
            [CANONICAL_PROFILE, "string", "builtins"],
            [CANONICAL_PROFILE, "string", "dict"],
        ]
        for key in sorted(value):
            body.append(
                [
                    CANONICAL_PROFILE,
                    "entry",
                    [
                        [CANONICAL_PROFILE, "string", key],
                        _to_wire(value[key]),
                    ],
                ]
            )
        return [CANONICAL_PROFILE, "mapping", body]
    raise CanonicalTermError(
        "CANONICAL_TYPE_REFUSED",
        f"unsupported type {type(value).__name__}",
    )


def _normalize_int_fields(int_fields: frozenset[str] | set[str] | tuple[str, ...] | None) -> frozenset[str] | None:
    if int_fields is None:
        return None
    if type(int_fields) not in (frozenset, set, tuple):
        raise CanonicalTermError(
            "CANONICAL_INT_FIELDS_REFUSED",
            "int_fields must be a frozenset, set, or tuple of str",
        )
    names = frozenset(int_fields)
    if not all(type(name) is str for name in names):
        raise CanonicalTermError(
            "CANONICAL_INT_FIELDS_REFUSED",
            "int_fields names must be exact str",
        )
    return names


@dataclass(frozen=True, slots=True)
class CanonicalTerm:
    """omega-canonical-v1 term. Float is refused. Bool is not an int.

    AuthorityEffect: None. authorized_by: None.
    """

    kind: str
    canonical_text: str
    profile: Literal["omega-canonical-v1"] = CANONICAL_PROFILE
    authority_effect: Literal["None"] = AUTHORITY_EFFECT
    authorized_by: None = AUTHORIZED_BY

    def __post_init__(self) -> None:
        if self.profile != CANONICAL_PROFILE:
            raise CanonicalTermError(
                "CANONICAL_PROFILE_REFUSED",
                "profile must stay omega-canonical-v1",
            )
        if self.authority_effect != "None" or self.authorized_by is not None:
            raise CanonicalTermError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "authority_effect must stay None and authorized_by must stay None",
            )
        if type(self.canonical_text) is not str or not self.canonical_text:
            raise CanonicalTermError(
                "CANONICAL_TEXT_REFUSED",
                "canonical_text must be a non-empty str",
            )

    @classmethod
    def parse(
        cls,
        value: object,
        *,
        expect: str | None = None,
        int_fields: frozenset[str] | set[str] | tuple[str, ...] | None = None,
    ) -> CanonicalTerm:
        fields = _normalize_int_fields(int_fields)
        kind = _check_canonical(value, expect=expect, int_fields=fields, path="$")
        wire = _to_wire(value)
        text = json.dumps(wire, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        if "NaN" in text or "Infinity" in text:
            raise CanonicalTermError("CANONICAL_FLOAT_REFUSED", "float is refused")
        return cls(kind=kind, canonical_text=text)

    def receipt_sha256(self) -> str:
        """Receipt digest of the canonical text. Not an authority grant."""
        return hashlib.sha256(self.canonical_text.encode("utf-8")).hexdigest()


def canonical_term(
    value: object,
    *,
    expect: str | None = None,
    int_fields: frozenset[str] | set[str] | tuple[str, ...] | None = None,
) -> CanonicalTerm:
    """Build a canonical term. Reject float. Reject bool when expect is int."""
    return CanonicalTerm.parse(value, expect=expect, int_fields=int_fields)


def require_exact_int(value: object, field_name: str) -> int:
    """Return value when it is an exact int. Bool and float are refused."""
    canonical_term(value, expect="int")
    if type(value) is not int:
        raise CanonicalTermError(
            "CANONICAL_INT_REFUSED",
            f"{field_name} must be an exact int",
        )
    return value


@dataclass(frozen=True, slots=True)
class BudgetDefaultsV1:
    """Per-bout ceilings. max_cost_microusd == 0 disables paid dispatch."""

    max_rounds: int
    compute_budget: int
    max_cost_microusd: int

    def __post_init__(self) -> None:
        rounds = _budget_int(self.max_rounds, "max_rounds")
        compute = _budget_int(self.compute_budget, "compute_budget")
        cost = _budget_int(self.max_cost_microusd, "max_cost_microusd")
        _spec_require(
            1 <= rounds <= 10,
            "BUDGET_INVALID",
            "max_rounds must be an exact int from 1 through 10",
        )
        _spec_require(
            compute >= 1,
            "BUDGET_INVALID",
            "compute_budget must be an exact int >= 1",
        )
        _spec_require(
            cost >= 0,
            "BUDGET_INVALID",
            "max_cost_microusd must be an exact int >= 0",
        )

    def paid_dispatch_enabled(self) -> bool:
        """False when max_cost_microusd is 0. Zero is not an open ceiling."""
        return self.max_cost_microusd > 0

    def within(self, ceiling: BudgetDefaultsV1) -> bool:
        return (
            self.max_rounds <= ceiling.max_rounds
            and self.compute_budget <= ceiling.compute_budget
            and self.max_cost_microusd <= ceiling.max_cost_microusd
        )


def _budget_int(value: object, field_name: str) -> int:
    try:
        return require_exact_int(value, field_name)
    except CanonicalTermError as exc:
        raise SpecializationError("BUDGET_INVALID", f"{field_name} {exc.detail}") from exc


@dataclass(frozen=True, slots=True)
class StageBindingV1:
    """One act in the seven-act plan and the ports that act may use."""

    stage_id: str
    act: str
    ports: tuple[PortName, ...]

    def __post_init__(self) -> None:
        _spec_require(
            type(self.stage_id) is str and _IDENTIFIER_RE.fullmatch(self.stage_id) is not None,
            "STAGE_INVALID",
            "stage_id must be a lowercase identifier",
        )
        _spec_require(self.act in ACTS, "STAGE_INVALID", f"act must be one of {ACTS}")
        _spec_require(
            type(self.ports) is tuple
            and len(self.ports) > 0
            and all(type(port) is PortName for port in self.ports)
            and len(set(self.ports)) == len(self.ports),
            "STAGE_INVALID",
            "ports must be a non-empty tuple of distinct PortName values",
        )


@dataclass(frozen=True, slots=True)
class SwarmSpecializationV1:
    """Narrowing-only specialization. Child ports and terminals stay inside the parent."""

    specialization_id: str
    ancestry: tuple[str, ...]
    required_skills: tuple[str, ...]
    licensed_ports: frozenset[PortName]
    stage_plan: tuple[StageBindingV1, ...]
    routing_terminals: frozenset[RoutingTerminal]
    budget: BudgetDefaultsV1
    authority_effect: Literal["None"] = AUTHORITY_EFFECT
    authorized_by: None = AUTHORIZED_BY

    def __post_init__(self) -> None:
        _spec_require(
            self.authority_effect == "None" and self.authorized_by is None,
            "AUTHORITY_EFFECT_FORBIDDEN",
            "authority_effect must stay None and authorized_by must stay None",
        )
        _spec_require(
            type(self.specialization_id) is str
            and _IDENTIFIER_RE.fullmatch(self.specialization_id) is not None,
            "SPECIALIZATION_ID_INVALID",
            "specialization_id must be a lowercase identifier",
        )
        _spec_require(
            type(self.ancestry) is tuple
            and len(self.ancestry) >= 1
            and self.ancestry[0] == WOLAND_ANCESTOR
            and all(type(item) is str for item in self.ancestry)
            and len(set(self.ancestry)) == len(self.ancestry),
            "WOLAND_INHERITANCE_REQUIRED",
            f"ancestry must start with {WOLAND_ANCESTOR} and contain no repeats",
        )
        is_base = self.ancestry == (WOLAND_ANCESTOR,) and self.specialization_id == WOLAND_BASE_ID
        _spec_require(
            is_base or (len(self.ancestry) >= 2 and self.ancestry[-1] == self.specialization_id),
            "WOLAND_INHERITANCE_REQUIRED",
            "ancestry must end with specialization_id",
        )
        _spec_require(
            type(self.required_skills) is tuple
            and WOLAND_SKILL in self.required_skills
            and all(
                type(skill) is str and _SKILL_RE.fullmatch(skill) is not None
                for skill in self.required_skills
            )
            and len(set(self.required_skills)) == len(self.required_skills),
            "WOLAND_SKILL_REQUIRED",
            "required_skills must be distinct /skill-names including /woland",
        )
        _spec_require(
            type(self.licensed_ports) is frozenset
            and len(self.licensed_ports) > 0
            and all(type(port) is PortName for port in self.licensed_ports),
            "PORTS_INVALID",
            "licensed_ports must be a non-empty frozenset of PortName",
        )
        _spec_require(
            type(self.stage_plan) is tuple
            and len(self.stage_plan) > 0
            and all(type(stage) is StageBindingV1 for stage in self.stage_plan),
            "STAGE_PLAN_INVALID",
            "stage_plan must be a non-empty tuple of StageBindingV1",
        )
        stage_ids = [stage.stage_id for stage in self.stage_plan]
        _spec_require(
            len(set(stage_ids)) == len(stage_ids),
            "STAGE_PLAN_INVALID",
            "duplicate stage_id in stage_plan",
        )
        acts = [ACTS.index(stage.act) for stage in self.stage_plan]
        _spec_require(
            acts == sorted(acts),
            "STAGE_PLAN_INVALID",
            "stages must follow act order I..VII",
        )
        used_ports = {port for stage in self.stage_plan for port in stage.ports}
        _spec_require(
            used_ports <= self.licensed_ports,
            "PORT_NOT_LICENSED",
            "stage_plan uses ports outside licensed_ports",
        )
        _spec_require(
            type(self.routing_terminals) is frozenset
            and len(self.routing_terminals) > 0
            and all(type(terminal) is RoutingTerminal for terminal in self.routing_terminals),
            "ROUTING_TERMINALS_INVALID",
            "routing_terminals must be a non-empty frozenset of RoutingTerminal",
        )
        _spec_require(
            type(self.budget) is BudgetDefaultsV1,
            "BUDGET_INVALID",
            "budget must be BudgetDefaultsV1",
        )

    def validate_within(self, ceiling: SwarmSpecializationV1) -> None:
        """Refuse a child that is not a subset of the parent ports, terminals, and budget."""
        _spec_require(
            type(ceiling) is SwarmSpecializationV1,
            "CEILING_INVALID",
            "ceiling must be SwarmSpecializationV1",
        )
        _spec_require(
            self.ancestry[: len(ceiling.ancestry)] == ceiling.ancestry,
            "ANCESTRY_WIDENING",
            "child ancestry must extend parent ancestry",
        )
        _spec_require(
            self.licensed_ports <= ceiling.licensed_ports,
            "PORT_WIDENING",
            "a child specialization cannot license new ports",
        )
        _spec_require(
            self.routing_terminals <= ceiling.routing_terminals,
            "TERMINAL_WIDENING",
            "a child specialization cannot add routing terminals",
        )
        _spec_require(
            self.budget.within(ceiling.budget),
            "BUDGET_WIDENING",
            "a child budget cannot exceed its parent budget",
        )


def specialize(
    parent: SwarmSpecializationV1,
    *,
    specialization_id: str,
    extra_skills: tuple[str, ...] = (),
    licensed_ports: frozenset[PortName] | None = None,
    stage_plan: tuple[StageBindingV1, ...] | None = None,
    routing_terminals: frozenset[RoutingTerminal] | None = None,
    budget: BudgetDefaultsV1 | None = None,
) -> SwarmSpecializationV1:
    """Derive a child and run the narrowing check against the parent."""
    _spec_require(
        type(parent) is SwarmSpecializationV1,
        "CEILING_INVALID",
        "parent must be SwarmSpecializationV1",
    )
    ports = parent.licensed_ports if licensed_ports is None else licensed_ports
    terminals = parent.routing_terminals if routing_terminals is None else routing_terminals
    child_budget = parent.budget if budget is None else budget
    _spec_require(
        type(ports) is frozenset and ports <= parent.licensed_ports,
        "PORT_WIDENING",
        "a child cannot license new ports",
    )
    _spec_require(
        type(terminals) is frozenset and terminals <= parent.routing_terminals,
        "TERMINAL_WIDENING",
        "a child cannot add routing terminals",
    )
    _spec_require(
        type(child_budget) is BudgetDefaultsV1 and child_budget.within(parent.budget),
        "BUDGET_WIDENING",
        "a child budget cannot exceed its parent budget",
    )
    if stage_plan is None:
        plan = tuple(
            StageBindingV1(
                stage_id=stage.stage_id,
                act=stage.act,
                ports=tuple(port for port in stage.ports if port in ports),
            )
            for stage in parent.stage_plan
            if any(port in ports for port in stage.ports)
        )
    else:
        plan = stage_plan
    child = SwarmSpecializationV1(
        specialization_id=specialization_id,
        ancestry=(*parent.ancestry, specialization_id),
        required_skills=tuple(dict.fromkeys((*parent.required_skills, *extra_skills))),
        licensed_ports=ports,
        stage_plan=plan,
        routing_terminals=terminals,
        budget=child_budget,
    )
    child.validate_within(parent)
    return child


def _base_stage_plan() -> tuple[StageBindingV1, ...]:
    return (
        StageBindingV1(
            stage_id="intake",
            act="I",
            ports=(PortName.WOLAND_RUNTIME, PortName.IMMUNE_ANTIBODIES),
        ),
        StageBindingV1(
            stage_id="retinue_debate",
            act="II",
            ports=(PortName.WOLAND_RUNTIME, PortName.SEAT_TRANSPORT),
        ),
        StageBindingV1(
            stage_id="carrier_measurement",
            act="III",
            ports=(PortName.CODA_EVALUATION, PortName.SGT_EMISSION),
        ),
        StageBindingV1(
            stage_id="gauge_break",
            act="IV",
            ports=(PortName.SEAT_TRANSPORT,),
        ),
        StageBindingV1(
            stage_id="gluing_audit",
            act="V",
            ports=(PortName.LGGR_GLUING,),
        ),
        StageBindingV1(
            stage_id="compost",
            act="VI",
            ports=(PortName.IMMUNE_ANTIBODIES, PortName.PROMPT_GENEALOGY),
        ),
        StageBindingV1(
            stage_id="terminal_gate",
            act="VII",
            ports=(
                PortName.NATIVE_BOUT,
                PortName.SGT_EMISSION,
                PortName.OEOP_ANTI_SKILL,
                PortName.OEOP_LEARNING,
                PortName.ENVELOPE_STORE,
            ),
        ),
    )


WOLAND_BASE_SPECIALIZATION_V1 = SwarmSpecializationV1(
    specialization_id=WOLAND_BASE_ID,
    ancestry=(WOLAND_ANCESTOR,),
    required_skills=(WOLAND_SKILL,),
    licensed_ports=frozenset(PortName),
    stage_plan=_base_stage_plan(),
    routing_terminals=frozenset(RoutingTerminal),
    budget=BudgetDefaultsV1(max_rounds=4, compute_budget=100, max_cost_microusd=2_000_000),
)


@dataclass(frozen=True, slots=True)
class RuntimeRefusalV1:
    """Offline-seam refusal. Pre-dispatch carries no spend. AuthorityEffect: None."""

    code: str
    dispatch_phase: DispatchPhase
    detail: str
    authority_effect: Literal["None"] = AUTHORITY_EFFECT
    authorized_by: None = AUTHORIZED_BY

    def __post_init__(self) -> None:
        if type(self.code) is not str or not self.code.strip():
            raise ValueError("code must be a non-empty string")
        if self.dispatch_phase not in _DISPATCH_PHASES:
            raise ValueError(
                f"dispatch_phase must be one of {sorted(_DISPATCH_PHASES)}, "
                f"got {self.dispatch_phase!r}"
            )
        if type(self.detail) is not str or not self.detail.strip():
            raise ValueError("detail must be a non-empty string")
        if self.authority_effect != "None" or self.authorized_by is not None:
            raise ValueError("authority_effect must stay None and authorized_by must stay None")

    @property
    def is_budget_chargeable(self) -> bool:
        return self.dispatch_phase == "POST_DISPATCH_UNKNOWN"

    def receipt_sha256(self) -> str:
        """Receipt digest of the refusal fields."""
        term = canonical_term(
            {
                "authority_effect": self.authority_effect,
                "code": self.code,
                "detail": self.detail,
                "dispatch_phase": self.dispatch_phase,
            }
        )
        return term.receipt_sha256()


def _payload_for_canonical(payload: object) -> object:
    if type(payload) is not bytes:
        return payload

    def _refuse_float(_token: str) -> object:
        raise CanonicalTermError("CANONICAL_FLOAT_REFUSED", "float is refused in payload")

    try:
        decoded = payload.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise CanonicalTermError(
            "CANONICAL_TEXT_REFUSED",
            "payload bytes are not utf-8",
        ) from exc
    try:
        return json.loads(decoded, parse_float=_refuse_float)
    except CanonicalTermError:
        raise
    except json.JSONDecodeError as exc:
        raise CanonicalTermError(
            "CANONICAL_TEXT_REFUSED",
            "payload bytes are not canonical json",
        ) from exc


def offline_seam(
    payload: object = None,
    *,
    max_cost_microusd: object = 0,
    int_fields: frozenset[str] | set[str] | tuple[str, ...] | None = None,
) -> RuntimeRefusalV1:
    """Offline seam. Always returns RuntimeRefusalV1. Does not dispatch or spawn.

    max_cost_microusd 0 selects PAID_DISPATCH_DISABLED. Any other exact
    non-negative int still returns IsolationUnavailable. Bool is not accepted
    as that int. Float is refused.
    """
    try:
        if payload is not None:
            canonical_term(_payload_for_canonical(payload), int_fields=int_fields)
        cost = require_exact_int(max_cost_microusd, "max_cost_microusd")
    except CanonicalTermError as exc:
        return RuntimeRefusalV1(
            code=exc.code,
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail=exc.detail,
        )
    if cost < 0:
        return RuntimeRefusalV1(
            code="BUDGET_INVALID",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail="max_cost_microusd must be an exact int >= 0",
        )
    if cost == 0:
        return RuntimeRefusalV1(
            code="PAID_DISPATCH_DISABLED",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail="max_cost_microusd is 0: paid dispatch is off",
        )
    return RuntimeRefusalV1(
        code="ISOLATION_UNAVAILABLE",
        dispatch_phase="PRE_DISPATCH_REFUSED",
        detail="offline seam does not dispatch; sandbox result is IsolationUnavailable",
    )


@dataclass(frozen=True, slots=True)
class SandboxHostResult:
    """Host sandbox result. The only outcome this module can hold is IsolationUnavailable."""

    outcome: Literal["IsolationUnavailable"]
    code: Literal["ISOLATION_UNAVAILABLE"]
    detail: str
    command_executed: Literal[False] = False
    isolation_applied: Literal[False] = False
    authority_effect: Literal["None"] = AUTHORITY_EFFECT
    authorized_by: None = AUTHORIZED_BY

    def __post_init__(self) -> None:
        if self.outcome != "IsolationUnavailable":
            raise ValueError("sandbox result on this host is IsolationUnavailable")
        if self.code != "ISOLATION_UNAVAILABLE":
            raise ValueError("sandbox code must stay ISOLATION_UNAVAILABLE")
        if self.command_executed is not False or self.isolation_applied is not False:
            raise ValueError("this host does not apply isolation and does not execute a command")
        if type(self.detail) is not str or not self.detail.strip():
            raise ValueError("detail must be a non-empty string")
        if self.authority_effect != "None" or self.authorized_by is not None:
            raise ValueError("authority_effect must stay None and authorized_by must stay None")

    def as_refusal(self) -> RuntimeRefusalV1:
        return RuntimeRefusalV1(
            code=self.code,
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail=self.detail,
        )


def sandbox_result(command: object = None) -> SandboxHostResult:
    """Return IsolationUnavailable for this host. The command is not executed.

    There is no successful isolation return from this function.
    """
    del command
    if os.name == "nt":
        detail = WINDOWS_ISOLATION_REFUSAL
    else:
        detail = POSIX_ISOLATION_REFUSAL
    result = SandboxHostResult(
        outcome="IsolationUnavailable",
        code="ISOLATION_UNAVAILABLE",
        detail=detail,
        command_executed=False,
        isolation_applied=False,
    )
    if result.outcome != "IsolationUnavailable" or result.isolation_applied is not False:
        raise ValueError("sandbox result on this host is IsolationUnavailable")
    return result


__all__ = [
    "ACTS",
    "AUTHORITY_EFFECT",
    "AUTHORIZED_BY",
    "BASE_ID",
    "BudgetDefaultsV1",
    "CANONICAL_PROFILE",
    "CanonicalTerm",
    "CanonicalTermError",
    "PortName",
    "POSIX_ISOLATION_REFUSAL",
    "RoutingTerminal",
    "RuntimeRefusalV1",
    "SandboxHostResult",
    "SpecializationError",
    "StageBindingV1",
    "SwarmSpecializationV1",
    "TERMS",
    "WINDOWS_ISOLATION_REFUSAL",
    "WOLAND_ANCESTOR",
    "WOLAND_BASE_ID",
    "WOLAND_BASE_SPECIALIZATION_V1",
    "WOLAND_SKILL",
    "canonical_term",
    "offline_seam",
    "require_exact_int",
    "sandbox_result",
    "specialize",
]
