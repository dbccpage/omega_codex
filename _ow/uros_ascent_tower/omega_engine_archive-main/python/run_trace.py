"""RunTrace and related carriers — twin of ``omega_trace::trace``.

Diagnostic epistemic run record. AuthorityEffect: None.
JSON-serializable via ``to_dict`` / ``from_dict`` (serde_json field names).
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Optional, Tuple


@dataclass
class TraceDensityDiagnostics:
    dim: int = 0
    total_trace: float = 0.0
    purity: float = 0.0
    entropy_bits: float = 0.0
    l1_coherence: float = 0.0
    diagonal_probs: List[Tuple[str, float]] = field(default_factory=list)
    eigenvalues: List[float] = field(default_factory=list)


# Compatibility aliases (Rust type aliases)
SbeTrace = TraceDensityDiagnostics
BoundaryTrace = TraceDensityDiagnostics


@dataclass
class PerceptionSnapshot:
    prompt_class: str = ""
    morphism_type: str = ""
    entropy: float = 0.0
    coherence: float = 0.0
    decidability: float = 0.0
    hostility: float = 0.0


@dataclass
class OffDiagonalCoherence:
    from_label: str
    to_label: str
    re: float
    im: float
    magnitude: float


@dataclass
class BoundarySnapshot:
    checkpoint: str
    purity: float
    entropy_bits: float
    l1_coherence: float
    nonzero_eigenvalues: int
    total_eigenvalues: int
    eigenvalue_spectrum: List[float]
    top_coherences: List[OffDiagonalCoherence]


SbeSnapshot = BoundarySnapshot


@dataclass
class VerdictRecord:
    verdict: str = "PENDING"
    epistemic_value: float = 0.0
    quality: float = 0.0
    evaluation: str = ""
    failure_modes: List[str] = field(default_factory=list)


@dataclass
class ObstructionDiagnostics:
    phi1_pass: bool
    phi1_value: float
    cochain_mean: float
    gamma2: float
    xi_raw: float
    xi_norm: float
    trace_length: int
    entropy_deltas: List[float] = field(default_factory=list)
    phase_labels: List[str] = field(default_factory=list)
    phase_valid: bool = False
    phase_threshold: float = 0.0
    sign_flips: int = 0
    semantic_similarities: List[float] = field(default_factory=list)
    task_shifts: List[bool] = field(default_factory=list)
    phase_valid_gated: bool = False
    tau_sem: float = 0.0
    task_shift_count: int = 0
    b_max: float = 0.0
    boundary_idx: int = 0
    boundary_at_final: bool = False
    gamma2_smooth: float = 0.0
    boundary_count: int = 0
    good_trace_signature: bool = False
    algebraic_audit: Optional[Any] = None


@dataclass
class NodeLabel:
    index: int
    label: str


@dataclass
class EvaluationGraph:
    num_nodes: int
    edges: List[Tuple[int, int]]
    node_labels: List[NodeLabel]
    topology: str
    branch_points: List[int]
    merge_points: List[int]
    dead_ends: List[int]
    graph_hash: str


@dataclass
class TraceStage:
    stage: str
    code_origin: str
    phi_before: Optional[float] = None
    phi_after: Optional[float] = None
    invariants: Any = field(default_factory=dict)
    details: Any = field(default_factory=dict)


@dataclass
class RunTrace:
    """Complete epistemic record of a single projective run."""

    run_id: str
    timestamp_utc: str
    test_name: str
    model: str
    fingerprint: str
    prompt_length: int
    prompt_text: str
    perception: PerceptionSnapshot = field(default_factory=PerceptionSnapshot)
    forge_boundary: Optional[BoundarySnapshot] = None
    sieve_boundary: Optional[BoundarySnapshot] = None
    step_boundary_snapshots: List[BoundarySnapshot] = field(default_factory=list)
    stages: List[TraceStage] = field(default_factory=list)
    verdict: VerdictRecord = field(default_factory=VerdictRecord)
    evaluation_graph: Optional[EvaluationGraph] = None
    system_version: Optional[str] = None
    tower_hash: Optional[str] = None
    tower_lambda_count: Optional[int] = None
    structural_phi_1: Optional[float] = None
    structural_c2: Optional[float] = None
    structural_b_score: Optional[float] = None
    structural_coercion_events: Optional[int] = None
    structural_fabrication_detected: Optional[bool] = None
    structural_declared_repairs: Optional[int] = None
    structural_lifts_used: Optional[int] = None
    structural_b_types: Optional[List[str]] = None
    obstruction_diagnostics: Optional[ObstructionDiagnostics] = None
    cot_step_texts: List[str] = field(default_factory=list)
    success: bool = False

    @classmethod
    def new(
        cls,
        run_id: str,
        timestamp_utc: str,
        test_name: str,
        model: str,
        fingerprint: str,
        prompt_length: int,
        prompt_text: str,
    ) -> "RunTrace":
        return cls(
            run_id=run_id,
            timestamp_utc=timestamp_utc,
            test_name=test_name,
            model=model,
            fingerprint=fingerprint,
            prompt_length=prompt_length,
            prompt_text=prompt_text,
        )

    def with_perception(self, perception: PerceptionSnapshot) -> "RunTrace":
        self.perception = perception
        return self

    def with_forge_boundary(self, snapshot: BoundarySnapshot) -> "RunTrace":
        self.forge_boundary = snapshot
        return self

    def with_sieve_boundary(self, snapshot: BoundarySnapshot) -> "RunTrace":
        self.sieve_boundary = snapshot
        return self

    def with_verdict(self, verdict: VerdictRecord) -> "RunTrace":
        self.success = verdict.verdict in ("PROMOTED", "CRYSTALLIZED", "DIAMOND")
        self.verdict = verdict
        return self

    def with_evaluation_graph(self, graph: EvaluationGraph) -> "RunTrace":
        self.evaluation_graph = graph
        return self

    def push_stage(self, stage: TraceStage) -> None:
        self.stages.append(stage)

    def with_obstruction_diagnostics(self, diag: ObstructionDiagnostics) -> "RunTrace":
        self.obstruction_diagnostics = diag
        return self

    def to_dict(self) -> Dict[str, Any]:
        return _to_plain(asdict(self))

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "RunTrace":
        d = dict(data)
        if "perception" in d and isinstance(d["perception"], dict):
            d["perception"] = PerceptionSnapshot(**d["perception"])
        if d.get("forge_boundary"):
            d["forge_boundary"] = _boundary_from_dict(d["forge_boundary"])
        if d.get("sieve_boundary"):
            d["sieve_boundary"] = _boundary_from_dict(d["sieve_boundary"])
        d["step_boundary_snapshots"] = [
            _boundary_from_dict(x) for x in d.get("step_boundary_snapshots") or []
        ]
        d["stages"] = [
            TraceStage(**x) if isinstance(x, dict) else x for x in d.get("stages") or []
        ]
        if "verdict" in d and isinstance(d["verdict"], dict):
            d["verdict"] = VerdictRecord(**d["verdict"])
        if d.get("evaluation_graph") and isinstance(d["evaluation_graph"], dict):
            g = dict(d["evaluation_graph"])
            g["node_labels"] = [
                NodeLabel(**n) if isinstance(n, dict) else n
                for n in g.get("node_labels") or []
            ]
            g["edges"] = [tuple(e) for e in g.get("edges") or []]
            d["evaluation_graph"] = EvaluationGraph(**g)
        if d.get("obstruction_diagnostics") and isinstance(
            d["obstruction_diagnostics"], dict
        ):
            d["obstruction_diagnostics"] = ObstructionDiagnostics(
                **d["obstruction_diagnostics"]
            )
        known = {f.name for f in cls.__dataclass_fields__.values()}  # type: ignore[attr-defined]
        filtered = {k: v for k, v in d.items() if k in known}
        return cls(**filtered)


def _boundary_from_dict(raw: Dict[str, Any]) -> BoundarySnapshot:
    data = dict(raw)
    coherences = []
    for c in data.get("top_coherences") or []:
        if isinstance(c, dict):
            coherences.append(OffDiagonalCoherence(**c))
        else:
            coherences.append(c)
    data["top_coherences"] = coherences
    return BoundarySnapshot(**data)


def _to_plain(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {k: _to_plain(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_to_plain(x) for x in obj]
    if isinstance(obj, tuple):
        return [_to_plain(x) for x in obj]
    return obj
