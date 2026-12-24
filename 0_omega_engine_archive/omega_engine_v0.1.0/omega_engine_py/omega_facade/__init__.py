import math
from dataclasses import dataclass as dataclass, field as field
from enum import Enum as Enum
from typing import (
    Any as Any,
    List as List,
    Mapping as Mapping,
    Optional as Optional,
    Sequence as Sequence,
    Union as Union,
)

from omega_contract_core.kinds import AuthorityEffect as AuthorityEffect
from omega_types.evidence import EvidenceCeiling as EvidenceCeiling


# 1. RefusalSource
class RefusalSource(Enum):
    Refusal = "Refusal"
    Repair = "Repair"
    OracleNeeded = "OracleNeeded"
    CurvatureLedger = "CurvatureLedger"
    Residual = "Residual"


# 2. ScopedNegativeTerminal
class ScopedNegativeTerminal(Enum):
    NoRule = "NoRule"


# 3. Outcome
class Outcome:
    def __init__(self, kind: str, value: Any) -> None:
        self.kind = kind
        self.value = value

    @classmethod
    def Terminal(cls, t: Any) -> "Outcome":
        return cls("Terminal", t)

    @classmethod
    def ScopedNegative(cls, s: ScopedNegativeTerminal) -> "Outcome":
        return cls("ScopedNegative", s)

    @classmethod
    def Refused(cls, r: RefusalSource) -> "Outcome":
        return cls("Refused", r)

    def authority_terminal(self) -> Optional[Any]:
        if self.kind == "Terminal":
            return self.value
        return None

    def is_refused(self) -> bool:
        return self.kind == "Refused"

    def is_scoped_negative(self) -> bool:
        return self.kind == "ScopedNegative"

    def __eq__(self, other: Any) -> bool:
        if not isinstance(other, Outcome):
            return NotImplemented
        return self.kind == other.kind and self.value == other.value

    def __repr__(self) -> str:
        return f"Outcome.{self.kind}({self.value!r})"


# 4. TraceRecord & TraceLedger (mirroring omega_epk::core)
@dataclass
class TraceRecord:
    trace_id: str
    task_id: str
    stage: str
    parent_trace_id: Optional[str]
    input_hash: str
    output_hash: str
    cost: float
    residual_risk: float
    evaluator_pass: bool

    def __post_init__(self) -> None:
        if not self.trace_id:
            raise ValueError("TraceRecord trace_id cannot be empty")
        if not self.task_id:
            raise ValueError("TraceRecord task_id cannot be empty")
        if not self.input_hash:
            raise ValueError("TraceRecord input_hash cannot be empty")
        if not self.output_hash:
            raise ValueError("TraceRecord output_hash cannot be empty")
        if not math.isfinite(self.cost) or self.cost < 0.0:
            raise ValueError("TraceRecord cost must be finite and non-negative")
        if not math.isfinite(self.residual_risk) or self.residual_risk < 0.0:
            raise ValueError(
                "TraceRecord residual_risk must be finite and non-negative"
            )


class TraceLedger:
    def __init__(self) -> None:
        self.records: dict[str, TraceRecord] = {}

    @classmethod
    def from_records(cls, records: Sequence[TraceRecord]) -> "TraceLedger":
        ledger = cls()
        for r in records:
            ledger.insert(r)
        return ledger

    def insert(self, record: TraceRecord) -> None:
        self.records[record.trace_id] = record

    def get(self, trace_id: str) -> Optional[TraceRecord]:
        return self.records.get(trace_id)

    def resolve_boundary(self, comp: "CompositionRecord") -> str:
        left = self.get(comp.left_trace_id)
        if left is None:
            raise KeyError(f"Unknown trace {comp.left_trace_id}")
        right = self.get(comp.right_trace_id)
        if right is None:
            raise KeyError(f"Unknown trace {comp.right_trace_id}")
        if left.output_hash != right.input_hash:
            raise ValueError(
                f"Unglued: left output {left.output_hash} != right input {right.input_hash}"
            )
        return left.output_hash


# 5. CompositionRecord
@dataclass
class CompositionRecord:
    composed_trace_id: str
    left_trace_id: str
    right_trace_id: str
    local_left_pass: bool
    local_right_pass: bool
    global_pass: bool
    composed_cost: Optional[float] = None

    def __post_init__(self) -> None:
        if not self.composed_trace_id:
            raise ValueError("CompositionRecord composed_trace_id cannot be empty")
        if not self.left_trace_id:
            raise ValueError("CompositionRecord left_trace_id cannot be empty")
        if not self.right_trace_id:
            raise ValueError("CompositionRecord right_trace_id cannot be empty")
        if self.composed_cost is not None:
            if not math.isfinite(self.composed_cost) or self.composed_cost < 0.0:
                raise ValueError(
                    "CompositionRecord composed_cost must be finite and non-negative"
                )

    @classmethod
    def new(
        cls,
        composed_trace_id: str,
        left_trace_id: str,
        right_trace_id: str,
        local_left_pass: bool,
        local_right_pass: bool,
        global_pass: bool,
        composed_cost: Optional[float] = None,
    ) -> "CompositionRecord":
        return cls(
            composed_trace_id=composed_trace_id,
            left_trace_id=left_trace_id,
            right_trace_id=right_trace_id,
            local_left_pass=local_left_pass,
            local_right_pass=local_right_pass,
            global_pass=global_pass,
            composed_cost=composed_cost,
        )

    def local_product(self) -> bool:
        return self.local_left_pass and self.local_right_pass


# 6. EpkMetrics
@dataclass
class EpkMetrics:
    n: int
    lpr: float
    gpr: float
    avg_delta_eval: float
    ngd: float
    positive_defect_rate: float
    zero_defect_rate: float
    egd: float
    rke: Optional[float]
    nrke: Optional[float]
    avg_action_defect: Optional[float]
    notes: dict = field(default_factory=dict)


def evaluator_gluing_defect(comp: CompositionRecord) -> float:
    e1_e2 = 1 if comp.local_product() else 0
    eg = 1 if comp.global_pass else 0
    return float(eg - e1_e2)


def action_gluing_defect(
    comp: CompositionRecord, ledger: TraceLedger
) -> Optional[float]:
    if comp.composed_cost is None:
        return None
    left = ledger.get(comp.left_trace_id)
    right = ledger.get(comp.right_trace_id)
    if left is None or right is None:
        return None
    return float(comp.composed_cost - (left.cost + right.cost))


def calculate_metrics(
    comps: Sequence[CompositionRecord],
    ledger: Optional[TraceLedger] = None,
    rke: Optional[float] = None,
    nrke: Optional[float] = None,
    notes: Optional[dict] = None,
) -> EpkMetrics:
    if not comps:
        raise ValueError("empty comps set")

    for val, fld in [(rke, "rke"), (nrke, "nrke")]:
        if val is not None:
            if not math.isfinite(val) or val < 0.0:
                raise ValueError(f"{field} must be finite and non-negative")

    n = len(comps)
    lpr_count = 0
    gpr_count = 0
    delta_sum = 0.0
    ngd_count = 0
    pgd_count = 0
    zdr_count = 0
    egd_count = 0
    action_sum = 0.0
    action_count = 0

    for comp in comps:
        if comp.local_product():
            lpr_count += 1
        if comp.global_pass:
            gpr_count += 1

        defect = evaluator_gluing_defect(comp)
        delta_sum += defect
        if defect == -1.0:
            ngd_count += 1
        elif defect == 1.0:
            pgd_count += 1
        elif defect == 0.0:
            zdr_count += 1
        else:
            raise ValueError(f"invalid defect {defect}")

        if defect != 0.0:
            egd_count += 1

        if ledger is not None:
            act_def = action_gluing_defect(comp, ledger)
            if act_def is not None and math.isfinite(act_def):
                action_sum += act_def
                action_count += 1

    lpr = lpr_count / n
    gpr = gpr_count / n
    avg_delta_eval = delta_sum / n
    ngd = ngd_count / n
    positive_defect_rate = pgd_count / n
    zero_defect_rate = zdr_count / n
    egd = egd_count / n

    avg_action_defect = (action_sum / action_count) if action_count > 0 else None

    metrics = EpkMetrics(
        n=n,
        lpr=lpr,
        gpr=gpr,
        avg_delta_eval=avg_delta_eval,
        ngd=ngd,
        positive_defect_rate=positive_defect_rate,
        zero_defect_rate=zero_defect_rate,
        egd=egd,
        rke=rke,
        nrke=nrke,
        avg_action_defect=avg_action_defect,
        notes=notes or {},
    )

    validate_metric_identity(metrics, 1e-9)
    return metrics


def validate_metric_identity(metrics: EpkMetrics, tol: float) -> None:
    id1 = (metrics.gpr - metrics.lpr) - metrics.avg_delta_eval
    if abs(id1) > tol:
        raise ValueError(
            f"Metric identity failed: GPR-LPR={metrics.gpr - metrics.lpr} != avg_delta_eval={metrics.avg_delta_eval}"
        )

    partition = metrics.ngd + metrics.positive_defect_rate + metrics.zero_defect_rate
    if abs(partition - 1.0) > tol:
        raise ValueError(f"Metric identity failed: NGD+PGD+ZDR={partition} != 1.0")

    egd_check = metrics.ngd + metrics.positive_defect_rate
    if abs(metrics.egd - egd_check) > tol:
        raise ValueError(
            f"Metric identity failed: EGD={metrics.egd} != NGD+PGD={egd_check}"
        )


# 7. EpkResidualLedger
@dataclass
class EpkResidualLedger:
    ngd: float
    nrke: Optional[float]
    obstruction_status: Optional[Any] = None

    @classmethod
    def from_metrics(cls, metrics: EpkMetrics) -> "EpkResidualLedger":
        return cls(ngd=metrics.ngd, nrke=metrics.nrke)

    def with_obstruction_status(self, status: Any) -> "EpkResidualLedger":
        self.obstruction_status = status
        return self

    def authority_effect(self) -> AuthorityEffect:
        return AuthorityEffect.None_

    def as_outcome(self) -> Outcome:
        return Outcome.Refused(RefusalSource.Residual)
