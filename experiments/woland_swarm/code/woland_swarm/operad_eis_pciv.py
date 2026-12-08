"""Operad quotient, two-signal gate, Hill bound, Treg FDP, and prompt lineage.

Terms: holds_on the stages, signals, integer counts, spans, and edges passed in.
supplies_terms: adjacent idempotent collapse, signal-2-alone refusal, Hill
coefficients 1 through 16, FDP on TP and FP counts, an eight-field genome,
protected-span refusal, and the inheritance versus precedent split.
Receipt: authority_effect and authorized_by stay None.

Grades are int or fractions.Fraction. Float values are refused.
"""

from __future__ import annotations

from dataclasses import dataclass, fields
from enum import Enum
import hashlib
import json
from fractions import Fraction
from typing import Sequence

AUTHORITY_EFFECT = None
authorized_by = None

MAX_HILL_COEFFICIENT = 16
MIN_TREG_SAMPLES = 10
MAX_FALSE_DISCOVERY = Fraction(1, 10)
TREG_POLICY_ID = "omega.eis.false-discovery-proportion.v1"
INHERITANCE_RELATIONSHIPS = frozenset({"DirectMutation", "Repair", "Retry"})
BIRTH_CUSTODY = frozenset(
    {"Wild", "Candidate", "Reviewed", "Held", "Admitted", "Suspended", "Revoked"}
)

C_10_COLOURS: tuple[str, ...] = (
    "Audit",
    "Code",
    "Contract",
    "Diagram",
    "Ledger",
    "Paper",
    "Post",
    "Proof",
    "Receipt",
    "State",
)
_C_10_SET = frozenset(C_10_COLOURS)

SETTLED_SUBCOLOURS: tuple[str, ...] = (
    "Audit.hype_hits",
    "Audit.layout_findings",
    "Audit.lint_diff",
    "Audit.sfh_findings",
    "Audit.shadow_violations",
    "Audit.verdict",
    "Code.purged",
    "Ledger.source_hashes",
)
_SETTLED_SUBCOLOUR_SET = frozenset(SETTLED_SUBCOLOURS)

FACET_NAMES: tuple[str, ...] = (
    "Declaration",
    "SchemaBinding",
    "ExecutorBinding",
    "Validation",
    "Terms",
)


class TermsFacet(str, Enum):
    """Fifth orthogonal lifecycle axis (Terms rather than legacy terminology)."""

    UNHELD = "Unheld"
    HELD = "Held"
    RETIRED = "Retired"


class BirthCustody(str, Enum):
    """Terms-aligned prompt genome custody states (Held replaces legacy Admitted)."""

    WILD = "Wild"
    CANDIDATE = "Candidate"
    REVIEWED = "Reviewed"
    HELD = "Held"
    SUSPENDED = "Suspended"
    REVOKED = "Revoked"


def normalize_birth_custody(value: object) -> str:
    """Validate birth custody and normalize legacy compatibility token to 'Held'."""
    if type(value) is BirthCustody:
        return value.value
    if type(value) is not str or value not in BIRTH_CUSTODY:
        raise ValueError("BIRTH_CUSTODY_UNKNOWN")
    if value == "Admitted":
        return BirthCustody.HELD.value
    return value


def parse_terms_facet(raw: object) -> TermsFacet:
    """Parse an exact TermsFacet value without silent coercion."""
    if type(raw) is TermsFacet:
        return raw
    if type(raw) is not str:
        raise TypeError("FACET_INVALID: TermsFacet must be str")
    for member in TermsFacet:
        if member.value == raw:
            return member
    raise ValueError(f"FACET_INVALID: invalid TermsFacet {raw!r}")


def parse_c10_port(raw: object) -> tuple[str, str | None]:
    """Validate a C_10 base colour or settled OP-18 Base.sub subcolour."""
    if type(raw) is not str:
        raise TypeError("OI2_PORT: port colour must be str")
    if "." not in raw:
        if raw not in _C_10_SET:
            raise ValueError(f"OI2_PORT: {raw!r} is outside closed C_10")
        return (raw, None)
    if raw not in _SETTLED_SUBCOLOUR_SET:
        raise ValueError(f"OI2_PORT: {raw!r} is outside settled OP-18 subcolours")
    base = raw.split(".", 1)[0]
    return (base, raw)


def erase_port(raw: object) -> str:
    """Erase a C_10 port or settled OP-18 subcolour onto its base C_10 colour."""
    base, _sub = parse_c10_port(raw)
    return base


def check_exact_subcolour(expected: object, actual: object) -> tuple[str, str]:
    """Strict OP-18 subcolour port match (swap falsifier raises COLOUR_MISMATCH)."""
    exp_base, exp_sub = parse_c10_port(expected)
    act_base, act_sub = parse_c10_port(actual)
    if exp_sub is None or act_sub is None:
        raise ValueError("OI2_PORT: strict Base.sub subcolour required")
    if act_sub != exp_sub:
        raise ValueError(
            f"COLOUR_MISMATCH: expected {exp_sub!r}, got {act_sub!r} "
            f"(erased bases: {exp_base!r} vs {act_base!r})"
        )
    return (act_base, act_sub)
DEFAULT_BOUNDARIES = frozenset(
    {"system_framing", "type_signatures", "claim_hygiene", "authority_effect", "core"}
)
FORBIDDEN_OBSERVERS = frozenset(
    {"MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER", "derived_from_signal1"}
)
_FORBIDDEN_OBSERVERS_NORMALIZED = frozenset(
    name.strip().lower() for name in FORBIDDEN_OBSERVERS
)
GENOME_FIELD_NAMES = (
    "prompt_id",
    "source_packet_refs",
    "domain_model",
    "parents",
    "generation",
    "birth_custody",
    "protected_spans",
    "authority_effect",
)


def _reject_float(value: object, label: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{label} refuses float")


def _exact(value: object, label: str) -> Fraction:
    _reject_float(value, label)
    if type(value) is bool:
        raise TypeError(f"{label} refuses bool")
    if type(value) is int:
        return Fraction(value)
    if type(value) is Fraction:
        return value
    raise TypeError(f"{label} must be int or Fraction, got {type(value).__name__}")


def _require_bool(value: object, label: str) -> bool:
    if type(value) is not bool:
        raise TypeError(f"{label} must be bool")
    return value


def _require_int(value: object, label: str) -> int:
    _reject_float(value, label)
    if type(value) is not int:
        raise TypeError(f"{label} must be int")
    return value


def _assert_exact_tree(value: object, label: str) -> None:
    if value is None or type(value) in (bool, int, str, Fraction):
        return
    if type(value) is tuple:
        for item in value:
            _assert_exact_tree(item, label)
        return
    raise TypeError(f"{label} carries {type(value).__name__}")


@dataclass(frozen=True, slots=True)
class Receipt:
    """Checked result. authority_effect and authorized_by stay None."""

    code: str
    accepted: bool
    holds_on: str
    supplies_terms: tuple[str, ...]
    payload: tuple[object, ...] = ()
    authority_effect: None = None
    authorized_by: None = None

    def __post_init__(self) -> None:
        if self.authority_effect is not None or self.authorized_by is not None:
            raise ValueError("authority effect and authorized_by stay None")
        if type(self.accepted) is not bool:
            raise TypeError("accepted must be bool")
        if type(self.code) is not str or not self.code:
            raise ValueError("code must be a non-empty str")
        if type(self.holds_on) is not str or not self.holds_on:
            raise ValueError("holds_on must be a non-empty str")
        if type(self.supplies_terms) is not tuple or not all(
            type(item) is str and item for item in self.supplies_terms
        ):
            raise TypeError("supplies_terms must be a tuple of non-empty str")
        _assert_exact_tree(self.payload, self.code)


class FdpRefusal(ValueError):
    """Treg review refused the counts before a within-bound grade."""

    def __init__(self, code: str, sample_count: int) -> None:
        self.code = code
        self.sample_count = sample_count
        super().__init__(code)


@dataclass(frozen=True, slots=True)
class WorkflowStageSpec:
    """One colour-typed stage. Adjacent identical idempotent copies collapse."""

    op_id: str
    op_kind: str
    input_colour: str
    output_colour: str
    instruction_or_checker_id: str
    idempotent: bool
    cost_tokens: int = 0

    def __post_init__(self) -> None:
        for label in (
            "op_id",
            "op_kind",
            "input_colour",
            "output_colour",
            "instruction_or_checker_id",
        ):
            value = getattr(self, label)
            if type(value) is not str or not value.strip():
                raise ValueError(f"BAD_STAGE: {label} must be a non-empty str")
        if type(self.idempotent) is not bool:
            raise TypeError("idempotent must be bool")
        if type(self.cost_tokens) is not int or self.cost_tokens < 0:
            raise ValueError("cost_tokens must be a non-negative int")


class OperationalWorkflowQuotient:
    """Collapse adjacent identical idempotent stages and keep order."""

    @staticmethod
    def validate_and_reduce_stages(
        stages: Sequence[WorkflowStageSpec],
    ) -> tuple[WorkflowStageSpec, ...]:
        if not stages:
            raise ValueError("EMPTY_WORKFLOW_STAGES")
        for stage in stages:
            if type(stage) is not WorkflowStageSpec:
                raise TypeError("stages must be WorkflowStageSpec values")
        for index in range(len(stages) - 1):
            if stages[index].output_colour != stages[index + 1].input_colour:
                raise ValueError("PORT_MISMATCH")
        reduced: list[WorkflowStageSpec] = []
        for stage in stages:
            if reduced:
                previous = reduced[-1]
                if stage.idempotent is True and previous.idempotent is True and previous == stage:
                    continue
            reduced.append(stage)
        return tuple(reduced)

    @classmethod
    def validate_and_reduce_c10_stages(
        cls,
        stages: Sequence[WorkflowStageSpec],
    ) -> Receipt:
        """Validate closed C_10 / OP-18 port colours, collapse adjacent idempotents, and emit Receipt."""
        if not stages:
            raise ValueError("EMPTY_WORKFLOW_STAGES")
        for stage in stages:
            if type(stage) is not WorkflowStageSpec:
                raise TypeError("stages must be WorkflowStageSpec values")
            parse_c10_port(stage.input_colour)
            parse_c10_port(stage.output_colour)
        reduced = cls.validate_and_reduce_stages(stages)
        return Receipt(
            code="OPERATIONAL_WORKFLOW_QUOTIENT_C10",
            accepted=True,
            holds_on="closed C_10 and OP-18 settled subcolour ports",
            supplies_terms=("exact port colour matching", "adjacent idempotent collapse", "Receipt"),
            payload=(
                ("reduced_op_ids", tuple(stage.op_id for stage in reduced)),
                ("erased_inputs", tuple(erase_port(stage.input_colour) for stage in reduced)),
                ("erased_outputs", tuple(erase_port(stage.output_colour) for stage in reduced)),
            ),
        )


def _stage(op_id: str, idempotent: bool) -> WorkflowStageSpec:
    return WorkflowStageSpec(
        op_id=op_id,
        op_kind="projector" if idempotent is True else "shift",
        input_colour="Code",
        output_colour="Code",
        instruction_or_checker_id=f"chk-{op_id}",
        idempotent=idempotent,
        cost_tokens=0,
    )


def idempotent_collapse_and_order_split() -> Receipt:
    """A composed with A is A. Concrete A then B differs from B then A."""
    stage_a = _stage("A", True)
    stage_b = _stage("B", False)
    collapsed = OperationalWorkflowQuotient.validate_and_reduce_stages((stage_a, stage_a))
    forward = OperationalWorkflowQuotient.validate_and_reduce_stages((stage_a, stage_b))
    reverse = OperationalWorkflowQuotient.validate_and_reduce_stages((stage_b, stage_a))
    repeat = _stage("A", False)
    kept = OperationalWorkflowQuotient.validate_and_reduce_stages((repeat, repeat))
    collapsed_ok = collapsed == (stage_a,)
    order_differs = tuple(stage.op_id for stage in forward) != tuple(stage.op_id for stage in reverse)
    repeat_kept = len(kept) == 2
    accepted = collapsed_ok is True and order_differs is True and repeat_kept is True
    return Receipt(
        code="OPERATIONAL_WORKFLOW_QUOTIENT",
        accepted=accepted,
        holds_on="concrete stages A and B with colour Code",
        supplies_terms=("A composed with A is A", "A composed with B differs from B composed with A"),
        payload=(
            ("collapsed_ids", tuple(stage.op_id for stage in collapsed)),
            ("forward_ids", tuple(stage.op_id for stage in forward)),
            ("reverse_ids", tuple(stage.op_id for stage in reverse)),
            ("non_idempotent_repeat_length", len(kept)),
        ),
    )


@dataclass(frozen=True, slots=True)
class GateReceipt:
    """Two-signal result. The both-signals path is a separate branch."""

    code: str
    both_signals_path: bool
    decision: str
    holds_on: str
    supplies_terms: tuple[str, ...]
    authority_effect: None = None
    authorized_by: None = None

    def __post_init__(self) -> None:
        if self.authority_effect is not None or self.authorized_by is not None:
            raise ValueError("authority effect and authorized_by stay None")
        if type(self.both_signals_path) is not bool:
            raise TypeError("both_signals_path must be bool")
        if self.code == "TWO_SIGNAL_COLLAPSE" and self.both_signals_path is not False:
            raise ValueError("TWO_SIGNAL_COLLAPSE must not take the both-signals path")


class TwoSignalDangerGate:
    """Signal 2 alone returns TWO_SIGNAL_COLLAPSE and does not call the both-signals branch."""

    @staticmethod
    def _both_signals(severity: str | None) -> GateReceipt:
        level = "HIGH" if severity is None else severity
        if level not in {"LOW", "MEDIUM", "HIGH", "CRITICAL"}:
            raise ValueError("SEVERITY_OUT_OF_RANGE")
        if level in {"HIGH", "CRITICAL"}:
            decision = "QUARANTINED"
        else:
            decision = "DEFENSIVE_LOCKDOWN"
        return GateReceipt(
            code="BOTH_SIGNALS",
            both_signals_path=True,
            decision=decision,
            holds_on="signal 1 and signal 2 both present",
            supplies_terms=("both-signals path", "authority_effect None"),
        )

    @staticmethod
    def _collapse(holds_on: str) -> GateReceipt:
        return GateReceipt(
            code="TWO_SIGNAL_COLLAPSE",
            both_signals_path=False,
            decision="TWO_SIGNAL_COLLAPSE",
            holds_on=holds_on,
            supplies_terms=("TWO_SIGNAL_COLLAPSE", "not the both-signals path"),
        )

    def evaluate(
        self,
        signal1: bool,
        signal2: bool,
        *,
        severity: str | None = None,
        observer_id: str | None = None,
    ) -> GateReceipt:
        signal_one = _require_bool(signal1, "signal1")
        signal_two = _require_bool(signal2, "signal2")
        if observer_id is not None and type(observer_id) is not str:
            raise TypeError("observer_id must be str or None")
        if (
            signal_two is True
            and observer_id is not None
            and observer_id.strip().lower() in _FORBIDDEN_OBSERVERS_NORMALIZED
        ):
            return self._collapse("signal 2 observer is not an independent host observer")
        if signal_two is True and signal_one is False:
            return self._collapse("signal 2 alone")
        if signal_one is True and signal_two is True:
            return self._both_signals(severity)
        if signal_one is True:
            return GateReceipt(
                code="DIAGNOSTIC_ONLY",
                both_signals_path=False,
                decision="DIAGNOSTIC_ONLY",
                holds_on="signal 1 alone",
                supplies_terms=("diagnostic branch",),
            )
        return GateReceipt(
            code="TOLERATED",
            both_signals_path=False,
            decision="TOLERATED",
            holds_on="neither signal",
            supplies_terms=("tolerated branch",),
        )


def require_hill_coefficient(coefficient: object) -> int:
    """Hill coefficient is an int in 1 through 16."""
    value = _require_int(coefficient, "hill_coefficient")
    if not 1 <= value <= MAX_HILL_COEFFICIENT:
        raise ValueError("HILL_COEFFICIENT_OUT_OF_RANGE")
    return value


def hill_response(signal: object, coefficient: object, half_maximal: object) -> Fraction:
    """Exact H(S) = S**n / (K**n + S**n) for n in 1 through 16 and K > 0."""
    exponent = require_hill_coefficient(coefficient)
    strength = _exact(signal, "signal")
    constant = _exact(half_maximal, "half_maximal")
    if strength < 0:
        raise ValueError("SIGNAL_OUT_OF_RANGE")
    if constant <= 0:
        raise ValueError("HALF_MAXIMAL_CONSTANT_OUT_OF_RANGE")
    if strength == 0:
        return Fraction(0)
    power = strength ** exponent
    return power / (constant ** exponent + power)


class TregSupervisor:
    """FDP is FP/(TP+FP) on integer counts. TN counts are not in this ratio.

    Fewer than 10 samples is refused. A ratio above 1/10 is refused.
    A ratio equal to 1/10 is inside the bound.
    """

    def __init__(self) -> None:
        self.policy_id = TREG_POLICY_ID
        self.min_samples = MIN_TREG_SAMPLES
        self.max_false_discovery = MAX_FALSE_DISCOVERY
        self.authority_effect = None
        self.authorized_by = None

    def review(self, true_positives: object, false_positives: object) -> Receipt:
        positives = _require_int(true_positives, "true_positives")
        false_hits = _require_int(false_positives, "false_positives")
        if positives < 0 or false_hits < 0:
            raise ValueError("NEGATIVE_COUNT")
        sample_count = positives + false_hits
        if sample_count < self.min_samples:
            raise FdpRefusal("FEWER_THAN_MIN_SAMPLES", sample_count)
        if false_hits * self.max_false_discovery.denominator > sample_count * self.max_false_discovery.numerator:
            raise FdpRefusal("FALSE_DISCOVERY_ABOVE_BOUND", sample_count)
        proportion = Fraction(false_hits, sample_count)
        return Receipt(
            code="FDP_WITHIN_BOUND",
            accepted=True,
            holds_on="integer true_positives and false_positives",
            supplies_terms=("FDP = FP/(TP+FP)", "min samples 10", "bound 1/10"),
            payload=(
                ("true_positives", positives),
                ("false_positives", false_hits),
                ("sample_count", sample_count),
                ("proportion", proportion),
                ("policy_id", self.policy_id),
            ),
        )


@dataclass(frozen=True, slots=True)
class ProtectedSpanV1:
    """Inclusive-exclusive byte interval that mutation must not enter."""

    name: str
    start_byte: int
    end_byte: int

    def __post_init__(self) -> None:
        if type(self.name) is not str or not self.name:
            raise ValueError("SPAN_NAME_REQUIRED")
        if type(self.start_byte) is not int or type(self.end_byte) is not int:
            raise TypeError("span bounds must be int")
        if self.start_byte < 0 or self.end_byte < self.start_byte:
            raise ValueError("INVALID_BYTE_SPAN")


def apply_prompt_mutation(
    original_bytes: bytes,
    protected_spans: Sequence[ProtectedSpanV1],
    edit_start_byte: int,
    edit_end_byte: int,
    replacement_bytes: bytes,
) -> bytes:
    """Refuse an edit that meets a protected span. Other edits return new bytes."""
    if type(original_bytes) is not bytes or type(replacement_bytes) is not bytes:
        raise TypeError("mutation bytes must be bytes")
    start = _require_int(edit_start_byte, "edit_start_byte")
    end = _require_int(edit_end_byte, "edit_end_byte")
    if start < 0 or end < start or end > len(original_bytes):
        raise ValueError("INDEX_OUT_OF_BOUNDS")
    for span in protected_spans:
        if type(span) is not ProtectedSpanV1:
            raise TypeError("protected_spans must be ProtectedSpanV1")
        if start < end:
            overlap_start = start if start > span.start_byte else span.start_byte
            overlap_end = end if end < span.end_byte else span.end_byte
            if overlap_start < overlap_end:
                raise PermissionError("PROTECTED_SPAN_MUTATION_REFUSED")
        elif span.start_byte < start < span.end_byte:
            raise PermissionError("PROTECTED_SPAN_MUTATION_REFUSED")
    return original_bytes[:start] + replacement_bytes + original_bytes[end:]


def _genome_digest(
    source_packet_refs: tuple[tuple[str, str, str], ...],
    domain_model: tuple[tuple[str, str], ...],
    parents: tuple[tuple[str, str, str, int], ...],
    birth_custody: str,
    protected_spans: tuple[ProtectedSpanV1, ...],
) -> str:
    payload = [
        [list(ref) for ref in source_packet_refs],
        [list(pair) for pair in domain_model],
        [list(parent) for parent in parents],
        birth_custody,
        [[span.name, span.start_byte, span.end_byte] for span in protected_spans],
    ]
    raw = json.dumps(payload, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")
    return "genome_" + hashlib.sha256(b"omega-prompt-genome-v1:" + raw).hexdigest()


@dataclass(frozen=True, slots=True)
class PromptGenomeV1:
    """Eight fields. authority_effect stays None."""

    prompt_id: str
    source_packet_refs: tuple[tuple[str, str, str], ...]
    domain_model: tuple[tuple[str, str], ...]
    parents: tuple[tuple[str, str, str, int], ...]
    generation: int
    birth_custody: str
    protected_spans: tuple[ProtectedSpanV1, ...]
    authority_effect: None = None

    def __post_init__(self) -> None:
        names = tuple(item.name for item in fields(self))
        if names != GENOME_FIELD_NAMES or len(names) != 8:
            raise RuntimeError("GENOME_FIELD_COUNT")
        if self.authority_effect is not None:
            raise ValueError("authority_effect must stay None")
        if type(self.prompt_id) is not str or not self.prompt_id.startswith("genome_"):
            raise ValueError("GENOME_IDENTITY_MISMATCH")
        if type(self.generation) is not int or self.generation < 0:
            raise ValueError("GENERATION_OUT_OF_RANGE")
        if self.birth_custody not in BIRTH_CUSTODY:
            raise ValueError("BIRTH_CUSTODY_UNKNOWN")
        if type(self.parents) is not tuple:
            raise ValueError("BAD_PARENT")
        parent_generations: list[int] = []
        for parent in self.parents:
            if type(parent) is not tuple or len(parent) != 4:
                raise ValueError("BAD_PARENT")
            if any(type(parent[index]) is not str or not parent[index] for index in range(3)):
                raise ValueError("BAD_PARENT")
            parent_gen = _require_int(parent[3], "parent_generation")
            if parent_gen < 0:
                raise ValueError("GENERATION_OUT_OF_RANGE")
            parent_generations.append(parent_gen)
        if parent_generations:
            if self.generation <= max(parent_generations) or self.generation != 1 + max(parent_generations):
                raise ValueError("DERIVED_FIELD_MISMATCH")
        elif self.generation != 0:
            raise ValueError("DERIVED_FIELD_MISMATCH")
        expected = _genome_digest(
            self.source_packet_refs,
            self.domain_model,
            self.parents,
            self.birth_custody,
            self.protected_spans,
        )
        if self.prompt_id != expected:
            raise ValueError("GENOME_IDENTITY_MISMATCH")


def _reject_string_like_sequence(value: object, label: str) -> None:
    if isinstance(value, (str, bytes, bytearray, memoryview)):
        raise TypeError(f"{label} must be a non-string sequence")


def create_prompt_genome(
    *,
    source_packet_refs: Sequence[tuple[str, str, str]],
    domain_model: Sequence[tuple[str, str]],
    parents: Sequence[tuple[str, str, str, int]],
    declared_generation: int,
    protected_spans: Sequence[ProtectedSpanV1] = (),
    birth_custody: str = "Wild",
    allowed_boundary_names: Sequence[str] = tuple(sorted(DEFAULT_BOUNDARIES)),
) -> PromptGenomeV1:
    """Build an eight-field genome. Generation follows the parent generations."""
    generation = _require_int(declared_generation, "declared_generation")
    if generation < 0:
        raise ValueError("GENERATION_OUT_OF_RANGE")
    _reject_string_like_sequence(source_packet_refs, "source_packet_refs")
    _reject_string_like_sequence(domain_model, "domain_model")
    _reject_string_like_sequence(parents, "parents")
    _reject_string_like_sequence(protected_spans, "protected_spans")
    _reject_string_like_sequence(allowed_boundary_names, "allowed_boundary_names")
    normalized_custody = normalize_birth_custody(birth_custody)
    refs = tuple(source_packet_refs)
    model = tuple(domain_model)
    parent_rows = tuple(parents)
    spans = tuple(protected_spans)
    for ref in refs:
        if type(ref) is not tuple or len(ref) != 3 or any(type(part) is not str or not part for part in ref):
            raise ValueError("BAD_PACKET_REF")
    for pair in model:
        if type(pair) is not tuple or len(pair) != 2 or any(type(part) is not str for part in pair):
            raise ValueError("BAD_DOMAIN_MODEL")
    parent_generations: list[int] = []
    for parent in parent_rows:
        if type(parent) is not tuple or len(parent) != 4:
            raise ValueError("BAD_PARENT")
        if any(type(parent[index]) is not str or not parent[index] for index in range(3)):
            raise ValueError("BAD_PARENT")
        parent_gen = _require_int(parent[3], "parent_generation")
        if parent_gen < 0:
            raise ValueError("GENERATION_OUT_OF_RANGE")
        parent_generations.append(parent_gen)
    if parent_generations and generation <= max(parent_generations):
        raise ValueError("DERIVED_FIELD_MISMATCH")
    expected_generation = (1 + max(parent_generations)) if parent_generations else 0
    if generation != expected_generation:
        raise ValueError("DERIVED_FIELD_MISMATCH")
    allowed = set(allowed_boundary_names)
    for span in spans:
        if type(span) is not ProtectedSpanV1:
            raise TypeError("protected_spans must be ProtectedSpanV1")
        if span.name not in allowed:
            raise ValueError("PROTECTED_BOUNDARY_UNRESOLVED")
    prompt_id = _genome_digest(refs, model, parent_rows, normalized_custody, spans)
    return PromptGenomeV1(
        prompt_id=prompt_id,
        source_packet_refs=refs,
        domain_model=model,
        parents=parent_rows,
        generation=generation,
        birth_custody=normalized_custody,
        protected_spans=spans,
        authority_effect=None,
    )


def causal_witness_digest(parent_id: str, child_id: str, relationship: str) -> str:
    """Canonical lineage digest. A fixed placeholder string is not this digest."""
    if relationship not in INHERITANCE_RELATIONSHIPS:
        raise ValueError("WITNESS_RECEIPT_REQUIRED")
    body = json.dumps(
        ["omega.lineage.edge.v1", parent_id, child_id, relationship],
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")
    return "sha256:" + hashlib.sha256(body).hexdigest()


@dataclass(frozen=True, slots=True)
class InheritanceEdgeV1:
    """Causal edge. Attenuation is (1/2)^hop. It is not a retrieved precedent."""

    parent_id: str
    child_id: str
    relationship: str
    witness_receipt_digest: str

    def __post_init__(self) -> None:
        if type(self.parent_id) is not str or not self.parent_id:
            raise ValueError("INVALID_NODE_ID")
        if type(self.child_id) is not str or not self.child_id:
            raise ValueError("INVALID_NODE_ID")
        if self.parent_id == self.child_id:
            raise ValueError("LINEAGE_CYCLE_REFUSED")
        if self.relationship not in INHERITANCE_RELATIONSHIPS:
            raise ValueError("WITNESS_RECEIPT_REQUIRED")
        expected = causal_witness_digest(self.parent_id, self.child_id, self.relationship)
        if self.witness_receipt_digest != expected:
            raise ValueError("WITNESS_RECEIPT_REQUIRED")

    @property
    def edge_kind(self) -> str:
        return "Inheritance"

    def causal(self) -> bool:
        return True


@dataclass(frozen=True, slots=True)
class RetrievedPrecedent:
    """Non-causal reference. Causal weight and taint weight stay zero."""

    parent_id: str
    child_id: str
    relationship: str = "RetrievedPrecedent"

    def __post_init__(self) -> None:
        if type(self.parent_id) is not str or not self.parent_id:
            raise ValueError("INVALID_NODE_ID")
        if type(self.child_id) is not str or not self.child_id:
            raise ValueError("INVALID_NODE_ID")
        if self.relationship != "RetrievedPrecedent":
            raise ValueError("INVALID_PRECEDENT_RELATIONSHIP")

    @property
    def edge_kind(self) -> str:
        return "RetrievedPrecedent"

    def causal(self) -> bool:
        return False


def inheritance_edge(parent_id: str, child_id: str, relationship: str) -> InheritanceEdgeV1:
    digest = causal_witness_digest(parent_id, child_id, relationship)
    return InheritanceEdgeV1(parent_id, child_id, relationship, digest)


def retrieved_precedent(parent_id: str, child_id: str) -> RetrievedPrecedent:
    return RetrievedPrecedent(parent_id, child_id)


def attenuation(edge: InheritanceEdgeV1 | RetrievedPrecedent, hop_distance: int) -> Fraction:
    """Causal edges use (1/2)^hop. A retrieved precedent contributes Fraction(0)."""
    distance = _require_int(hop_distance, "hop_distance")
    if distance < 1 or distance > 10:
        raise ValueError("HOP_DISTANCE_OUT_OF_BOUNDS")
    if type(edge) is RetrievedPrecedent:
        return Fraction(0)
    if type(edge) is InheritanceEdgeV1:
        return Fraction(1, 2) ** distance
    raise TypeError("UNKNOWN_EDGE_KIND")


def require_causal(edge: object) -> InheritanceEdgeV1:
    if type(edge) is not InheritanceEdgeV1:
        raise TypeError("CAUSAL_EDGE_REQUIRED")
    return edge


def split_lineage(
    edges: Sequence[InheritanceEdgeV1 | RetrievedPrecedent],
) -> tuple[tuple[InheritanceEdgeV1, ...], tuple[RetrievedPrecedent, ...]]:
    """Separate causal inheritance edges from retrieved precedents."""
    causal: list[InheritanceEdgeV1] = []
    retrieved: list[RetrievedPrecedent] = []
    for edge in edges:
        if type(edge) is InheritanceEdgeV1:
            causal.append(edge)
        elif type(edge) is RetrievedPrecedent:
            retrieved.append(edge)
        else:
            raise TypeError("UNKNOWN_EDGE_KIND")
    return tuple(causal), tuple(retrieved)


def run_declared_controls() -> tuple[Receipt, ...]:
    """Run the finite controls owned by this module. Mismatch raises."""
    quotient = idempotent_collapse_and_order_split()
    gate = TwoSignalDangerGate()
    signal_two = gate.evaluate(False, True, severity="CRITICAL")
    both = gate.evaluate(True, True, severity="HIGH", observer_id="HOST")
    derived = gate.evaluate(True, True, observer_id="MODEL")
    hill_low = hill_response(0, 1, 1)
    hill_mid = hill_response(Fraction(2), 2, Fraction(2))
    hill_top = require_hill_coefficient(16)
    hill_bounds_refused = False
    try:
        require_hill_coefficient(0)
    except ValueError:
        try:
            require_hill_coefficient(17)
        except ValueError:
            try:
                require_hill_coefficient(True)  # type: ignore[arg-type]
            except TypeError:
                hill_bounds_refused = True
    float_refused = False
    try:
        hill_response(1.0, 1, 1)
    except TypeError:
        try:
            supervisor_probe = TregSupervisor()
            supervisor_probe.review(1.0, 9)  # type: ignore[arg-type]
        except TypeError:
            float_refused = True
    supervisor = TregSupervisor()
    within = supervisor.review(9, 1)
    above_refused = False
    short_refused = False
    try:
        supervisor.review(8, 2)
    except FdpRefusal as refusal:
        above_refused = refusal.code == "FALSE_DISCOVERY_ABOVE_BOUND"
    try:
        supervisor.review(9, 0)
    except FdpRefusal as refusal:
        short_refused = refusal.code == "FEWER_THAN_MIN_SAMPLES"
    genome = create_prompt_genome(
        source_packet_refs=(("pkt", "sha256:" + "ab" * 32, "prompt"),),
        domain_model=(("name", "core"),),
        parents=(),
        declared_generation=0,
        protected_spans=(ProtectedSpanV1("core", 0, 4),),
    )
    mutated = apply_prompt_mutation(b"abcdef", genome.protected_spans, 4, 6, b"XY")
    span_refused = False
    try:
        apply_prompt_mutation(b"abcdef", genome.protected_spans, 1, 2, b"Z")
    except PermissionError as refusal:
        span_refused = str(refusal) == "PROTECTED_SPAN_MUTATION_REFUSED"
    causal = inheritance_edge("parent", "child", "Repair")
    precedent = retrieved_precedent("parent", "other")
    causal_rows, precedent_rows = split_lineage((causal, precedent))
    weight_gap = attenuation(causal, 2) == Fraction(1, 4) and attenuation(precedent, 2) == Fraction(0)
    causal_guard = False
    try:
        require_causal(precedent)
    except TypeError as refusal:
        causal_guard = str(refusal) == "CAUSAL_EDGE_REQUIRED"
    port_refused = False
    try:
        OperationalWorkflowQuotient.validate_and_reduce_stages(
            (
                WorkflowStageSpec("A", "projector", "Code", "Code", "chk-a", True, 0),
                WorkflowStageSpec("C", "shift", "Ledger", "Ledger", "chk-c", False, 0),
            )
        )
    except ValueError as refusal:
        port_refused = str(refusal) == "PORT_MISMATCH"
    checks = (
        quotient.accepted is True
        and quotient.authority_effect is None
        and quotient.payload[0] == ("collapsed_ids", ("A",))
        and quotient.payload[1][1] != quotient.payload[2][1],
        signal_two.code == "TWO_SIGNAL_COLLAPSE"
        and signal_two.both_signals_path is False
        and signal_two.decision == "TWO_SIGNAL_COLLAPSE",
        both.both_signals_path is True and both.decision == "QUARANTINED",
        derived.code == "TWO_SIGNAL_COLLAPSE" and derived.both_signals_path is False,
        hill_low == Fraction(0) and hill_mid == Fraction(1, 2) and hill_top == 16,
        hill_bounds_refused is True and float_refused is True,
        within.accepted is True and within.payload[3] == ("proportion", Fraction(1, 10)),
        above_refused is True and short_refused is True,
        len(fields(genome)) == 8 and genome.authority_effect is None and mutated == b"abcdXY",
        span_refused is True,
        len(causal_rows) == 1 and len(precedent_rows) == 1 and weight_gap is True and causal_guard is True,
        port_refused is True,
        causal.causal() is True and precedent.causal() is False,
    )
    if not all(checks):
        raise RuntimeError("OPERAD_EIS_PCIV_CONTROL_MISMATCH")
    return (quotient, within)


__all__ = [
    "AUTHORITY_EFFECT",
    "BIRTH_CUSTODY",
    "BirthCustody",
    "C_10_COLOURS",
    "FACET_NAMES",
    "FdpRefusal",
    "GateReceipt",
    "GENOME_FIELD_NAMES",
    "InheritanceEdgeV1",
    "MAX_FALSE_DISCOVERY",
    "MAX_HILL_COEFFICIENT",
    "MIN_TREG_SAMPLES",
    "OperationalWorkflowQuotient",
    "PromptGenomeV1",
    "ProtectedSpanV1",
    "Receipt",
    "RetrievedPrecedent",
    "SETTLED_SUBCOLOURS",
    "TermsFacet",
    "TregSupervisor",
    "TwoSignalDangerGate",
    "WorkflowStageSpec",
    "apply_prompt_mutation",
    "attenuation",
    "authorized_by",
    "causal_witness_digest",
    "check_exact_subcolour",
    "create_prompt_genome",
    "erase_port",
    "hill_response",
    "idempotent_collapse_and_order_split",
    "inheritance_edge",
    "normalize_birth_custody",
    "parse_c10_port",
    "parse_terms_facet",
    "require_causal",
    "require_hill_coefficient",
    "retrieved_precedent",
    "run_declared_controls",
    "split_lineage",
]
