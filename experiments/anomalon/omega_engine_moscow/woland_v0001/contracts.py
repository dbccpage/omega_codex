"""Wave 1 typed boundary contracts for Topic 1 (woland).

AuthorityEffect: None.
GenesisEffect: None.
Terms (holds_on, supplies_terms, Receipt):
    These contracts define boundary validation, split-phase budget ledger
    settlement, narrowing specialization checks, and decision records without
    granting certification, execution, or promotion authority.
"""

from __future__ import annotations

import json
import re
from enum import Enum
from fractions import Fraction
from typing import Any, Literal

from pydantic import BaseModel, ConfigDict, Field, field_validator, model_validator

WOLAND_ANCESTOR = "omega.woland.swarm.v1"
WOLAND_BASE_ID = "woland.base"
WOLAND_SKILL = "/woland"
ACTS: tuple[str, ...] = ("I", "II", "III", "IV", "V", "VI", "VII")

_IDENTIFIER_RE = re.compile(r"^[a-z][a-z0-9_.-]*\Z")
_TASK_KEY_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:/@-]*\Z")
_SKILL_RE = re.compile(r"^/[a-z0-9]+(-[a-z0-9]+)*\Z")

ALLOWED_CARRIER_CONTEXT_KEYS: frozenset[str] = frozenset(
    {
        "subject_path",
        "subject_kind",
        "bout_id",
        "findings",
        "antibodies",
        "evidence_receipt",
    }
)

FORBIDDEN_NESTED_KEYS: frozenset[str] = frozenset(
    {
        "api_key",
        "apikey",
        "auth_token",
        "authorization",
        "bearer",
        "credential",
        "credentials",
        "expected",
        "answer",
        "solution",
        "ground_truth",
        "held_out_terms",
        "omega_provider_secret_headers",
        "passwd",
        "password",
        "private_key",
        "secret",
        "secrets",
        "token",
    }
)

_SECRET_VALUE_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\bsk-[A-Za-z0-9_-]{8,}"),
    re.compile(r"\bbearer\s+[A-Za-z0-9._-]{8,}", re.IGNORECASE),
    re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----"),
)


def _require_exact_str(value: Any, field_name: str) -> str:
    if type(value) is not str:
        raise ValueError(f"{field_name} must be an exact str")
    if not value or value.strip() != value:
        raise ValueError(f"{field_name} must be a non-empty trimmed string")
    return value


def _require_exact_int(value: Any, field_name: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{field_name} must be an exact int (bool is refused)")
    return value


def _require_exact_bool(value: Any, field_name: str) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{field_name} must be an exact bool")
    return value


def _is_forbidden_nested_key(key: str) -> bool:
    lowered = key.strip().lower()
    if lowered in FORBIDDEN_NESTED_KEYS:
        return True
    if lowered.startswith("expected_") or lowered.endswith("_expected"):
        return True
    return lowered.endswith(("_secret", "_token", "_password", "_api_key", "_credential"))


def _validate_carrier_value(value: Any, path: str) -> Any:
    if value is None or type(value) in (str, int, bool):
        if type(value) is str:
            for pattern in _SECRET_VALUE_PATTERNS:
                if pattern.search(value):
                    raise ValueError(f"CARRIER_SECRET_VALUE_REFUSED at {path}")
        return value
    if isinstance(value, float):
        raise ValueError(f"CARRIER_FLOAT_REFUSED at {path}")
    if isinstance(value, dict):
        cleaned: dict[str, Any] = {}
        for raw_key, item in value.items():
            if type(raw_key) is not str or not raw_key:
                raise ValueError(f"CARRIER_KEY_INVALID at {path}")
            if _is_forbidden_nested_key(raw_key):
                raise ValueError(f"CARRIER_FORBIDDEN_NESTED_KEY:{raw_key} at {path}")
            cleaned[raw_key] = _validate_carrier_value(item, f"{path}.{raw_key}")
        return cleaned
    if isinstance(value, (list, tuple)):
        return [
            _validate_carrier_value(item, f"{path}[{idx}]")
            for idx, item in enumerate(value)
        ]
    raise ValueError(f"CARRIER_UNSUPPORTED_TYPE:{type(value).__name__} at {path}")


def canonical_json_dumps(value: Any) -> str:
    """Serialize JSON canonically while refusing floats and non-JSON objects (W-02 / OBS-02)."""
    if value is None or type(value) in (str, int, bool):
        return json.dumps(value, ensure_ascii=False)
    if isinstance(value, float):
        raise ValueError("CANONICAL_JSON_FLOAT_REFUSED: floats are not permitted")
    if isinstance(value, dict):
        parts: list[str] = []
        for key in sorted(value.keys(), key=lambda k: (type(k) is not str, str(k))):
            if type(key) is not str:
                raise ValueError("CANONICAL_JSON_KEY_REFUSED: object keys must be str")
            parts.append(f"{json.dumps(key, ensure_ascii=False)}:{canonical_json_dumps(value[key])}")
        return "{" + ",".join(parts) + "}"
    if isinstance(value, (list, tuple)):
        return "[" + ",".join(canonical_json_dumps(item) for item in value) + "]"
    raise ValueError(f"CANONICAL_JSON_TYPE_REFUSED: unsupported type {type(value).__name__}")


class WolandBoutRequestV1(BaseModel):
    """Typed boundary contract for dispatching a Woland bout (OPP-11)."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    schema_version: Literal["omega.woland.bout-request.v1"] = "omega.woland.bout-request.v1"
    objective: str
    task_key: str
    carrier_context: dict[str, Any] = Field(default_factory=dict)
    fixture_mode: bool = True
    max_rounds: int = Field(default=4, ge=1)
    terms_ref: str
    authority_effect: Literal["None"] = "None"

    @field_validator("objective", "terms_ref", mode="before")
    @classmethod
    def _validate_nonempty_trimmed_text(cls, value: Any, info: Any) -> str:
        return _require_exact_str(value, info.field_name)

    @field_validator("task_key", mode="before")
    @classmethod
    def _validate_task_key(cls, value: Any) -> str:
        parsed = _require_exact_str(value, "task_key")
        if _TASK_KEY_RE.fullmatch(parsed) is None:
            raise ValueError("task_key must match canonical identifier pattern")
        return parsed

    @field_validator("fixture_mode", mode="before")
    @classmethod
    def _validate_fixture_mode(cls, value: Any) -> bool:
        return _require_exact_bool(value, "fixture_mode")

    @field_validator("max_rounds", mode="before")
    @classmethod
    def _validate_max_rounds(cls, value: Any) -> int:
        return _require_exact_int(value, "max_rounds")

    @field_validator("carrier_context", mode="before")
    @classmethod
    def _validate_carrier_context(cls, value: Any) -> dict[str, Any]:
        if type(value) is not dict:
            raise ValueError("carrier_context must be an exact dict")
        validated: dict[str, Any] = {}
        for key, item in value.items():
            if type(key) is not str:
                raise ValueError("carrier_context keys must be exact strings")
            if key not in ALLOWED_CARRIER_CONTEXT_KEYS:
                raise ValueError(f"CARRIER_KEY_NOT_ALLOWLISTED:{key}")
            validated[key] = _validate_carrier_value(item, f"carrier_context.{key}")
        return validated


class BudgetLedgerPhaseV1(str, Enum):
    """Split-phase budget settlement states separating pre-wire refusals from wire ambiguity."""

    PRE_DISPATCH_REFUSED = "PRE_DISPATCH_REFUSED"
    POST_DISPATCH_UNKNOWN = "POST_DISPATCH_UNKNOWN"
    SETTLED = "SETTLED"


class BudgetLedgerSettlement(BaseModel):
    """Deterministic settlement record for a reserved budget attempt (OPP-03)."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    schema_version: Literal["omega.woland.budget-settlement.v1"] = "omega.woland.budget-settlement.v1"
    attempt_id: str
    phase: BudgetLedgerPhaseV1
    reserved_microusd: int = Field(ge=0)
    charged_microusd: int = Field(ge=0)
    refunded_microusd: int = Field(ge=0)
    auto_refund_suppressed: bool
    model_calls_delta: int = Field(ge=0)
    preflight_refusals_delta: int = Field(ge=0)
    reason_code: str
    authority_effect: Literal["None"] = "None"

    @field_validator("attempt_id", "reason_code", mode="before")
    @classmethod
    def _validate_strings(cls, value: Any, info: Any) -> str:
        return _require_exact_str(value, info.field_name)

    @field_validator(
        "reserved_microusd",
        "charged_microusd",
        "refunded_microusd",
        "model_calls_delta",
        "preflight_refusals_delta",
        mode="before",
    )
    @classmethod
    def _validate_exact_ints(cls, value: Any, info: Any) -> int:
        return _require_exact_int(value, info.field_name)

    @field_validator("auto_refund_suppressed", mode="before")
    @classmethod
    def _validate_exact_bools(cls, value: Any) -> bool:
        return _require_exact_bool(value, "auto_refund_suppressed")

    @model_validator(mode="after")
    def _enforce_phase_invariants(self) -> BudgetLedgerSettlement:
        if self.charged_microusd + self.refunded_microusd != self.reserved_microusd:
            raise ValueError("charged + refunded must equal reserved_microusd")
        if self.phase is BudgetLedgerPhaseV1.PRE_DISPATCH_REFUSED:
            if self.charged_microusd != 0 or self.refunded_microusd != self.reserved_microusd:
                raise ValueError("PRE_DISPATCH_REFUSED must charge 0 and refund reservation")
            if self.auto_refund_suppressed:
                raise ValueError("PRE_DISPATCH_REFUSED must not suppress reservation refund")
            if self.model_calls_delta != 0 or self.preflight_refusals_delta != 1:
                raise ValueError(
                    "PRE_DISPATCH_REFUSED must increment preflight_refusals without model_calls"
                )
        elif self.phase is BudgetLedgerPhaseV1.POST_DISPATCH_UNKNOWN:
            if self.charged_microusd != self.reserved_microusd or self.refunded_microusd != 0:
                raise ValueError("POST_DISPATCH_UNKNOWN must retain conservative full charge")
            if not self.auto_refund_suppressed:
                raise ValueError("POST_DISPATCH_UNKNOWN must suppress auto-refund")
            if self.model_calls_delta != 1 or self.preflight_refusals_delta != 0:
                raise ValueError("POST_DISPATCH_UNKNOWN must count 1 model_call and 0 preflight")
        elif self.phase is BudgetLedgerPhaseV1.SETTLED:
            if self.auto_refund_suppressed:
                raise ValueError("SETTLED must not mark auto_refund_suppressed")
            if self.model_calls_delta != 1 or self.preflight_refusals_delta != 0:
                raise ValueError("SETTLED must count 1 model_call and 0 preflight")
        return self

    @classmethod
    def pre_dispatch_refusal(
        cls, *, attempt_id: str, reserved_microusd: int, reason_code: str
    ) -> BudgetLedgerSettlement:
        return cls(
            attempt_id=attempt_id,
            phase=BudgetLedgerPhaseV1.PRE_DISPATCH_REFUSED,
            reserved_microusd=reserved_microusd,
            charged_microusd=0,
            refunded_microusd=reserved_microusd,
            auto_refund_suppressed=False,
            model_calls_delta=0,
            preflight_refusals_delta=1,
            reason_code=reason_code,
        )

    @classmethod
    def post_dispatch_unknown(
        cls, *, attempt_id: str, reserved_microusd: int, reason_code: str
    ) -> BudgetLedgerSettlement:
        return cls(
            attempt_id=attempt_id,
            phase=BudgetLedgerPhaseV1.POST_DISPATCH_UNKNOWN,
            reserved_microusd=reserved_microusd,
            charged_microusd=reserved_microusd,
            refunded_microusd=0,
            auto_refund_suppressed=True,
            model_calls_delta=1,
            preflight_refusals_delta=0,
            reason_code=reason_code,
        )

    @classmethod
    def settled(
        cls,
        *,
        attempt_id: str,
        reserved_microusd: int,
        billed_microusd: int,
        reason_code: str = "SETTLED_OK",
    ) -> BudgetLedgerSettlement:
        exact_billed = _require_exact_int(billed_microusd, "billed_microusd")
        exact_reserved = _require_exact_int(reserved_microusd, "reserved_microusd")
        if exact_billed < 0 or exact_billed > exact_reserved:
            raise ValueError("billed_microusd must satisfy 0 <= billed_microusd <= reserved_microusd")
        return cls(
            attempt_id=attempt_id,
            phase=BudgetLedgerPhaseV1.SETTLED,
            reserved_microusd=exact_reserved,
            charged_microusd=exact_billed,
            refunded_microusd=exact_reserved - exact_billed,
            auto_refund_suppressed=False,
            model_calls_delta=1,
            preflight_refusals_delta=0,
            reason_code=reason_code,
        )


class SplitPhaseBudgetLedger:
    """In-memory never-reset micro-USD ledger enforcing OPP-03 settlement rules."""

    def __init__(self, limit_microusd: int) -> None:
        limit = _require_exact_int(limit_microusd, "limit_microusd")
        if limit < 0:
            raise ValueError("limit_microusd must be non-negative")
        self.limit_microusd = limit
        self.spent_microusd = 0
        self.reserved_microusd = 0
        self.model_calls = 0
        self.preflight_refusals = 0
        self._active_reservations: dict[str, int] = {}
        self._settlements: dict[str, BudgetLedgerSettlement] = {}

    @property
    def available_microusd(self) -> int:
        return self.limit_microusd - self.spent_microusd - self.reserved_microusd

    def reserve(self, attempt_id: str, amount_microusd: int) -> None:
        ident = _require_exact_str(attempt_id, "attempt_id")
        amount = _require_exact_int(amount_microusd, "amount_microusd")
        if amount < 0:
            raise ValueError("amount_microusd must be non-negative")
        if ident in self._active_reservations or ident in self._settlements:
            raise ValueError(f"duplicate attempt_id reservation: {ident}")
        if amount > self.available_microusd:
            raise ValueError("BUDGET_EXCEEDED: insufficient remaining microusd")
        self._active_reservations[ident] = amount
        self.reserved_microusd += amount

    def settle(self, settlement: BudgetLedgerSettlement) -> BudgetLedgerSettlement:
        if type(settlement) is not BudgetLedgerSettlement:
            raise TypeError("settlement must be BudgetLedgerSettlement")
        if settlement.attempt_id in self._settlements:
            raise ValueError(f"attempt_id already settled: {settlement.attempt_id}")
        reserved = self._active_reservations.get(settlement.attempt_id)
        if reserved is None:
            raise ValueError(f"unknown active reservation: {settlement.attempt_id}")
        if reserved != settlement.reserved_microusd:
            raise ValueError("settlement reserved_microusd does not match active reservation")
        del self._active_reservations[settlement.attempt_id]
        self.reserved_microusd -= reserved
        self.spent_microusd += settlement.charged_microusd
        self.model_calls += settlement.model_calls_delta
        self.preflight_refusals += settlement.preflight_refusals_delta
        self._settlements[settlement.attempt_id] = settlement
        return settlement


class WolDecisionRecordV1(BaseModel):
    """Typed record capturing open Topic 1 architectural decisions (WOL-DEC-01 / WOL-DEC-02)."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    schema_version: Literal["omega.woland.decision-record.v1"] = "omega.woland.decision-record.v1"
    decision_id: Literal["WOL-DEC-01", "WOL-DEC-02"]
    status: Literal["PROPOSED", "DEFERRED", "DECIDED"]
    title: str
    question: str
    options: tuple[str, ...] = Field(min_length=2)
    default_recommendation: str
    terms_ref: str
    falsifier_check: str
    authority_effect: Literal["None"] = "None"

    @field_validator(
        "title", "question", "default_recommendation", "terms_ref", "falsifier_check", mode="before"
    )
    @classmethod
    def _validate_text(cls, value: Any, info: Any) -> str:
        return _require_exact_str(value, info.field_name)

    @model_validator(mode="after")
    def _validate_options(self) -> WolDecisionRecordV1:
        if len(set(self.options)) != len(self.options):
            raise ValueError("options must be distinct")
        if self.default_recommendation not in self.options:
            raise ValueError("default_recommendation must be one of options")
        return self


WOL_DEC_01 = WolDecisionRecordV1(
    decision_id="WOL-DEC-01",
    status="PROPOSED",
    title="Gate YAML consolidation cadence (omega_retinue_specs vs PFP snapshot)",
    question=(
        "Should the 36 gate YAML specifications shared between Woland and PFP be "
        "isolated into one leaf omega_retinue_specs bundle or generated as versioned "
        "snapshots for PFP without attaching include_bytes watches to omega_contracts/build.rs?"
    ),
    options=("UNIFY_INTO_OMEGA_RETINUE_SPECS", "GENERATE_VERSIONED_PFP_SNAPSHOTS"),
    default_recommendation="UNIFY_INTO_OMEGA_RETINUE_SPECS",
    terms_ref="terms:moscow.woland.phase2.rq-wol-03",
    falsifier_check="Verify omega_contracts/build.rs has zero rebuild triggers from gate YAMLs and 36-file parity holds.",
)

WOL_DEC_02 = WolDecisionRecordV1(
    decision_id="WOL-DEC-02",
    status="PROPOSED",
    title="enforcement_governance_woland.rs runtime wiring boundary",
    question=(
        "Should code/rust/core/contracts/enforcement_governance_woland.rs remain "
        "Rust-checked only via checks_g08 and checks_g09 or also expose a Python-to-Rust "
        "diagnostic runtime bridge while keeping Woland::enforce() fail-closed to Blackrod?"
    ),
    options=("RUST_CHECKS_ONLY_PHASE2", "ADD_DIAGNOSTIC_ONLY_PYTHON_RUST_BRIDGE"),
    default_recommendation="RUST_CHECKS_ONLY_PHASE2",
    terms_ref="terms:moscow.woland.phase2.opp-07",
    falsifier_check="Assert Woland::enforce() fails closed with Err(GovernanceError) and emits diagnostic-only ReferToBlackrod.",
)

WOL_DECISIONS: tuple[WolDecisionRecordV1, ...] = (WOL_DEC_01, WOL_DEC_02)


class SwarmTypeV1(str, Enum):
    """Closed domain specializations of the Woland base swarm."""

    OPEN_TOPIC = "open-topic"
    RESEARCH_PAPER = "research-paper"
    SOFTWARE_DEV = "software-dev"
    PRODUCT_MGMT = "product-mgmt"
    GOVERNING_COUNCILS = "governing-councils"
    THANATOS = "thanatos"


class PortName(str, Enum):
    """Closed set of 11 estate ports matching omega_woland::specialization::PortName."""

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
    """Closed set of 7 routing terminals matching omega_types::routing::RoutingTerminal."""

    CHECK_PASSED = "CheckPassed"
    REQUIRES_LIFT = "RequiresLift"
    REPAIR = "Repair"
    REFUSAL = "Refusal"
    NO_RULE = "NoRule"
    BUDGET_UNKNOWN = "BudgetUnknown"
    REFUSED = "Refused"


class SpecializationError(ValueError):
    """Raised when a specialization violates structural or narrowing invariants."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


def _spec_require(condition: bool, code: str, message: str) -> None:
    if not condition:
        raise SpecializationError(code, message)


class BudgetDefaultsV1(BaseModel):
    """Per-bout ceilings; max_cost_microusd == 0 disables paid dispatch."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    max_rounds: int
    compute_budget: int
    max_cost_microusd: int

    @field_validator("max_rounds", "compute_budget", "max_cost_microusd", mode="before")
    @classmethod
    def _exact_ints(cls, value: Any, info: Any) -> int:
        if type(value) is not int:
            raise SpecializationError("BUDGET_INVALID", f"{info.field_name} must be an exact int")
        return value

    @model_validator(mode="after")
    def _check_bounds(self) -> BudgetDefaultsV1:
        _spec_require(
            1 <= self.max_rounds <= 10,
            "BUDGET_INVALID",
            "max_rounds must be from 1 through 10",
        )
        _spec_require(
            self.compute_budget >= 1,
            "BUDGET_INVALID",
            "compute_budget must be >= 1",
        )
        _spec_require(
            self.max_cost_microusd >= 0,
            "BUDGET_INVALID",
            "max_cost_microusd must be >= 0",
        )
        return self

    def within(self, ceiling: BudgetDefaultsV1) -> bool:
        return (
            self.max_rounds <= ceiling.max_rounds
            and self.compute_budget <= ceiling.compute_budget
            and self.max_cost_microusd <= ceiling.max_cost_microusd
        )


class StageBindingV1(BaseModel):
    """One stage in the 7-act Woland plan."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    stage_id: str
    act: str
    ports: tuple[PortName, ...]

    @model_validator(mode="after")
    def _check_stage(self) -> StageBindingV1:
        _spec_require(
            _IDENTIFIER_RE.fullmatch(self.stage_id) is not None,
            "STAGE_INVALID",
            "stage_id must be a lowercase identifier",
        )
        _spec_require(self.act in ACTS, "STAGE_INVALID", f"act must be one of {ACTS}")
        _spec_require(
            len(self.ports) > 0 and len(set(self.ports)) == len(self.ports),
            "STAGE_INVALID",
            "ports must be a non-empty tuple of distinct PortName values",
        )
        return self


class SwarmSpecializationV1(BaseModel):
    """Narrowing-only specialization contract matching omega_woland::SwarmSpecialization."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    specialization_id: str
    ancestry: tuple[str, ...]
    required_skills: tuple[str, ...]
    licensed_ports: frozenset[PortName]
    stage_plan: tuple[StageBindingV1, ...]
    routing_terminals: frozenset[RoutingTerminal]
    budget: BudgetDefaultsV1
    authority_effect: Literal["None"] = "None"

    @model_validator(mode="after")
    def _validate_structure(self) -> SwarmSpecializationV1:
        _spec_require(
            _IDENTIFIER_RE.fullmatch(self.specialization_id) is not None,
            "SPECIALIZATION_ID_INVALID",
            "specialization_id must be a lowercase identifier",
        )
        _spec_require(
            len(self.ancestry) >= 1
            and self.ancestry[0] == WOLAND_ANCESTOR
            and len(set(self.ancestry)) == len(self.ancestry),
            "WOLAND_INHERITANCE_REQUIRED",
            f"ancestry must start with {WOLAND_ANCESTOR} with no repeats",
        )
        is_base = self.ancestry == (WOLAND_ANCESTOR,) and self.specialization_id == WOLAND_BASE_ID
        _spec_require(
            is_base or (len(self.ancestry) >= 2 and self.ancestry[-1] == self.specialization_id),
            "WOLAND_INHERITANCE_REQUIRED",
            "ancestry must end with specialization_id",
        )
        _spec_require(
            WOLAND_SKILL in self.required_skills
            and all(_SKILL_RE.fullmatch(skill) is not None for skill in self.required_skills)
            and len(set(self.required_skills)) == len(self.required_skills),
            "WOLAND_SKILL_REQUIRED",
            "required_skills must be distinct /skill-names including /woland",
        )
        _spec_require(
            len(self.licensed_ports) > 0,
            "PORTS_INVALID",
            "licensed_ports must be non-empty",
        )
        _spec_require(
            len(self.stage_plan) > 0,
            "STAGE_PLAN_INVALID",
            "stage_plan must be non-empty",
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
            len(self.routing_terminals) > 0,
            "ROUTING_TERMINALS_INVALID",
            "routing_terminals must be non-empty",
        )
        return self

    def validate_within(self, ceiling: SwarmSpecializationV1) -> None:
        """Fail closed if this specialization widens ports, terminals, budgets, or ancestry."""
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
    """Derive a child SwarmSpecializationV1 and verify narrowing against parent."""
    ports = parent.licensed_ports if licensed_ports is None else licensed_ports
    terminals = parent.routing_terminals if routing_terminals is None else routing_terminals
    child_budget = parent.budget if budget is None else budget
    _spec_require(ports <= parent.licensed_ports, "PORT_WIDENING", "a child cannot license new ports")
    _spec_require(
        terminals <= parent.routing_terminals,
        "TERMINAL_WIDENING",
        "a child cannot add routing terminals",
    )
    _spec_require(
        child_budget.within(parent.budget),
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


WOLAND_BASE_SPECIALIZATION_V1 = SwarmSpecializationV1(
    specialization_id=WOLAND_BASE_ID,
    ancestry=(WOLAND_ANCESTOR,),
    required_skills=(WOLAND_SKILL,),
    licensed_ports=frozenset(PortName),
    stage_plan=(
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
    ),
    routing_terminals=frozenset(RoutingTerminal),
    budget=BudgetDefaultsV1(max_rounds=4, compute_budget=100, max_cost_microusd=2_000_000),
)


FLOW_HYSTERESIS_MIN = Fraction(4, 5)
FLOW_HYSTERESIS_MAX = Fraction(6, 5)
KL_SURPRISE_MIN = Fraction(3, 20)
KL_SURPRISE_MAX = Fraction(7, 2)


class SchedulerIntergateEnvelopeV1(BaseModel):
    """Exact-rational bounds for RQ-WOL-04 sequential scheduler verification."""

    model_config = ConfigDict(extra="forbid", frozen=True, arbitrary_types_allowed=True)

    stack_name: Literal["WF_RESEARCH_PFP", "OEARS", "Teamwork"]
    stage_count: Literal[7, 8, 11, 12]
    max_parallelism: Literal[1] = 1
    flow_hysteresis: Fraction
    kl_surprise: Fraction

    @field_validator("flow_hysteresis", "kl_surprise", mode="before")
    @classmethod
    def _require_fraction_or_int(cls, value: Any, info: Any) -> Fraction:
        if isinstance(value, Fraction):
            return value
        if type(value) is int:
            return Fraction(value, 1)
        raise ValueError(f"{info.field_name} must be an exact Fraction or int")

    @model_validator(mode="after")
    def _check_intergate_bands(self) -> SchedulerIntergateEnvelopeV1:
        if not (FLOW_HYSTERESIS_MIN <= self.flow_hysteresis <= FLOW_HYSTERESIS_MAX):
            raise ValueError("FLOW_HYSTERESIS_OUT_OF_BAND: must lie in [4/5, 6/5]")
        if not (KL_SURPRISE_MIN <= self.kl_surprise <= KL_SURPRISE_MAX):
            raise ValueError("KL_SURPRISE_OUT_OF_BAND: must lie in [3/20, 7/2]")
        return self


__all__ = [
    "ACTS",
    "ALLOWED_CARRIER_CONTEXT_KEYS",
    "BudgetDefaultsV1",
    "BudgetLedgerPhaseV1",
    "BudgetLedgerSettlement",
    "FLOW_HYSTERESIS_MAX",
    "FLOW_HYSTERESIS_MIN",
    "FORBIDDEN_NESTED_KEYS",
    "KL_SURPRISE_MAX",
    "KL_SURPRISE_MIN",
    "PortName",
    "RoutingTerminal",
    "SchedulerIntergateEnvelopeV1",
    "SpecializationError",
    "SplitPhaseBudgetLedger",
    "StageBindingV1",
    "SwarmSpecializationV1",
    "SwarmTypeV1",
    "WOLAND_ANCESTOR",
    "WOLAND_BASE_ID",
    "WOLAND_BASE_SPECIALIZATION_V1",
    "WOLAND_SKILL",
    "WOL_DECISIONS",
    "WOL_DEC_01",
    "WOL_DEC_02",
    "WolDecisionRecordV1",
    "WolandBoutRequestV1",
    "canonical_json_dumps",
    "specialize",
]
