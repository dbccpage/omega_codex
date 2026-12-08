"""
coda_atlas.F004_papers.000_genesis_alpha_program.007_fully_governed_and_auditable_agentic_ai_systems.code.dda_solver_tool

DDA Rational Solver Toolchain integration for LLM Proposal Workers.
Provides exact rational repair (Operation E) and residual projection (Operation R)
solvers to compute verifiable dual witnesses and valid Prime 000 declaration packets.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

# These retained DDC leaves are the existing exact implementations. Load them
# without modifying their archive, creating bytecode there, or exposing generic
# module names on sys.path. Their release manifest remains unchanged.
_DDC_ARCHIVE = Path(__file__).resolve().parents[5] / (
    "omega_engine_research_papers/infrastructure/workbench/reference_sources/"
    "discrete_deformation_calculus_package/code/ddc"
)


def _retained_solver(name: str):
    path = _DDC_ARCHIVE / f"{name}.py"
    module_name = f"{__name__}._retained_ddc_{name}"
    spec = importlib.util.spec_from_file_location(module_name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module  # Dataclasses resolve annotations here.
    try:
        exec(compile(path.read_bytes(), str(path), "exec"), module.__dict__)
    except BaseException:
        sys.modules.pop(module_name, None)
        raise
    return module


ExactRepairSolver = _retained_solver("exact_repair").ExactRepairSolver
ResidualProjector = _retained_solver("residual_projection").ResidualProjector

try:
    from .canonical_json import canonical_digest
    from .governed_swarm_engine import CandidateProposal, is_identifier
except ImportError:
    from canonical_json import canonical_digest  # type: ignore  # noqa: E402
    from governed_swarm_engine import CandidateProposal, is_identifier  # type: ignore  # noqa: E402


def _exact(value: Any) -> bool:
    return type(value) is int or type(value) is Fraction


def _edge_key(e: Tuple[str, str]) -> str:
    return f"{e[0]}->{e[1]}"


def _edge(e: Any) -> bool:
    return (
        type(e) in (tuple, list)
        and len(e) == 2
        and is_identifier(e[0])
        and is_identifier(e[1])
        and e[0] != e[1]
    )


def _defect_keys_ok(defect: Any, allowed: set) -> Optional[str]:
    if type(defect) is not dict:
        return "REFUSED_INVALID_DEFECT"
    for key, value in defect.items():
        # A key must be a real 2-tuple: tuple("ab") == ("a", "b") would otherwise
        # admit the string "ab", which the solvers then read as no edge at all.
        if type(key) is not tuple or key not in allowed:
            return "REFUSED_DEFECT_OFF_GRAPH"
        if not _exact(value):
            return "REFUSED_NON_EXACT_DEFECT"
    return None


def validate_graph_defect(
    vertices: List[str],
    edges: List[Tuple[str, str]],
    defect: Dict[Tuple[str, str], Fraction],
    gauge_vertex: Optional[str] = None,
) -> Optional[str]:
    """Refusal code for inputs the Woland solvers would silently misread, else None.

    Vertices are plain identifiers (so ``"u->v"`` edge keys cannot collide), edges
    join two declared vertices, with no self-loop, repeat or antiparallel twin, and
    every defect key is one declared edge as a tuple in its declared orientation.
    """
    if (
        type(vertices) not in (list, tuple)
        or not vertices
        or not all(is_identifier(v) for v in vertices)
    ):
        return "REFUSED_INVALID_VERTICES"
    vset = set(vertices)
    if len(vset) != len(vertices):
        return "REFUSED_INVALID_VERTICES"
    if gauge_vertex is not None and gauge_vertex not in vset:
        return "REFUSED_UNKNOWN_VERTEX"
    seen: set = set()
    for e in edges:
        if not _edge(e):
            return "REFUSED_INVALID_EDGE"
        if e[0] not in vset or e[1] not in vset:
            return "REFUSED_UNKNOWN_VERTEX"
        if frozenset(e) in seen:
            return "REFUSED_DUPLICATE_EDGE"
        seen.add(frozenset(e))
    return _defect_keys_ok(defect, {tuple(e) for e in edges})


def validate_cycle(
    cycle_edges: List[Tuple[str, str]], defect: Dict[Tuple[str, str], Fraction]
) -> Optional[str]:
    """Refusal code unless the edges form one closed simple directed cycle carrying the defect."""
    if len(cycle_edges) < 3 or not all(_edge(e) for e in cycle_edges):
        return "REFUSED_NOT_A_CYCLE"
    for (_, head), (tail, _) in zip(cycle_edges, cycle_edges[1:] + cycle_edges[:1]):
        if head != tail:
            return "REFUSED_NOT_A_CYCLE"
    if len({e[0] for e in cycle_edges}) != len(cycle_edges):
        return "REFUSED_NOT_A_CYCLE"
    code = _defect_keys_ok(defect, {tuple(e) for e in cycle_edges})
    return "REFUSED_DEFECT_OFF_CYCLE" if code == "REFUSED_DEFECT_OFF_GRAPH" else code


@dataclass(frozen=True)
class DDASolverReceipt:
    solver_type: str
    success: bool
    witness_id: str
    locus: str
    carrier_type: str
    primitive_difference: str
    raw_norm: Fraction
    residual_norm: Fraction
    payload: Dict[str, Any]
    computation_time_us: float
    error: Optional[str] = None
    # Full SHA-256 over operation, locus, graph, defect and solution. ``witness_id``
    # keeps its 48-bit display form, which two different graphs can share (DEV-191).
    witness_digest: str = ""


class DDASolverTool:
    """Tool bridge allowing LLM proposal workers to query deterministic rational solvers."""

    def __init__(self, observer_id: str = "obs_rational_solver"):
        self.observer_id = observer_id

    def solve_exact_repair(
        self,
        vertices: List[str],
        edges: List[Tuple[str, str]],
        defect: Dict[Tuple[str, str], Fraction],
        locus: str = "locus_state_car_01",
        gauge_vertex: Optional[str] = None,
    ) -> DDASolverReceipt:
        """Execute exact co-boundary repair (Operation E) on 1-cochains."""
        t0 = time.perf_counter_ns()
        invalid = validate_graph_defect(vertices, edges, defect, gauge_vertex)
        if invalid is not None:
            return DDASolverReceipt(
                solver_type="exact_repair",
                success=False,
                witness_id="WITNESS_REFUSED_INVALID_INPUT",
                locus=locus,
                carrier_type="discrete_state_carrier",
                primitive_difference="d_rho",
                raw_norm=Fraction(0),
                residual_norm=Fraction(0),
                payload={},
                computation_time_us=(time.perf_counter_ns() - t0) / 1000.0,
                error=invalid,
            )
        solver = ExactRepairSolver(vertices=vertices, edges=edges)
        receipt = solver.solve(defect=defect, gauge_vertex=gauge_vertex)
        t_us = (time.perf_counter_ns() - t0) / 1000.0

        if not receipt.success:
            return DDASolverReceipt(
                solver_type="exact_repair",
                success=False,
                witness_id="WITNESS_REFUSED_NON_ZERO_CURL",
                locus=locus,
                carrier_type="discrete_state_carrier",
                primitive_difference="d_rho",
                raw_norm=receipt.input_norm,
                residual_norm=receipt.residual_norm,
                payload={},
                computation_time_us=t_us,
                error=receipt.error or "EXACT_REPAIR_FAILED",
            )

        # Serialize potential for cryptographic witness fingerprint
        pot_serial = {k: str(v) for k, v in receipt.potential.items()}
        h = hashlib.sha256(json.dumps(pot_serial, sort_keys=True).encode()).hexdigest()[:12]
        witness_id = f"WITNESS_EXACT_RAT_{h.upper()}"

        declaration = {
            "grounding": "discrete_regime_G",
            "carrier": "discrete_state_carrier",
            "observer": self.observer_id,
            "primitive_difference": "d_rho",
            "zero_rel": "exact_zero_curl",
            "witness": witness_id,
            "quotient": "quotient_coboundary_space",
        }

        payload = {
            "op_letter": "E",
            "step_cost": 1,
            "potential": pot_serial,
            "gauge_vertex": receipt.gauge_vertex,
            "input_norm": str(receipt.input_norm),
            "residual_norm": str(receipt.residual_norm),
            "declaration": declaration,
        }

        digest = canonical_digest(
            {
                "op": "E",
                "locus": locus,
                "vertices": sorted(vertices),
                "edges": [list(e) for e in edges],
                "defect": {_edge_key(k): str(v) for k, v in sorted(defect.items())},
                "potential": pot_serial,
                "gauge_vertex": receipt.gauge_vertex,
            }
        )
        return DDASolverReceipt(
            solver_type="exact_repair",
            success=True,
            witness_id=witness_id,
            locus=locus,
            carrier_type="discrete_state_carrier",
            primitive_difference="d_rho",
            raw_norm=receipt.input_norm,
            residual_norm=receipt.residual_norm,
            payload=payload,
            computation_time_us=t_us,
            error=None,
            witness_digest=digest,
        )

    def project_residual_circulation(
        self,
        cycle_edges: List[Tuple[str, str]],
        defect: Dict[Tuple[str, str], Fraction],
        locus: str = "locus_fiber_rep_02",
        off_cycle: str = "refuse",
    ) -> DDASolverReceipt:
        """Decompose cycle defects into harmonic residual and exact tension (Operation R).

        Operation R sees only the cycle. With ``off_cycle="refuse"`` (the default) a
        defect key off the cycle is refused. With ``off_cycle="report"`` those keys
        are left unprojected and recorded in the payload and the witness digest as
        ``unprojected_defect``, so the receipt shows what R did not decompose.
        """
        t0 = time.perf_counter_ns()
        off: Dict[Tuple[str, str], Any] = {}
        if off_cycle == "report" and type(defect) is dict:
            on_cycle = {tuple(e) for e in cycle_edges if type(e) in (tuple, list)}
            off = {k: v for k, v in defect.items() if type(k) is tuple and k not in on_cycle}
            defect = {k: v for k, v in defect.items() if k not in off}
        invalid = (
            "REFUSED_INVALID_OFF_CYCLE_MODE" if off_cycle not in ("refuse", "report") else None
        )
        if invalid is None and not all(
            len(k) == 2 and all(is_identifier(x) for x in k) for k in off
        ):
            invalid = "REFUSED_DEFECT_OFF_GRAPH"
        if invalid is None and not all(_exact(v) for v in off.values()):
            invalid = "REFUSED_NON_EXACT_DEFECT"
        invalid = invalid or validate_cycle(cycle_edges, defect)
        unprojected = (
            {_edge_key(k): str(v) for k, v in sorted(off.items())} if invalid is None else {}
        )
        if invalid is not None:
            return DDASolverReceipt(
                solver_type="residual_projection",
                success=False,
                witness_id="WITNESS_REFUSED_INVALID_INPUT",
                locus=locus,
                carrier_type="fiber_carrier",
                primitive_difference="d_rho",
                raw_norm=Fraction(0),
                residual_norm=Fraction(0),
                payload={},
                computation_time_us=(time.perf_counter_ns() - t0) / 1000.0,
                error=invalid,
            )
        projector = ResidualProjector(cycle_edges=cycle_edges)
        receipt = projector.project(defect=defect)
        t_us = (time.perf_counter_ns() - t0) / 1000.0

        resid_serial = {f"{u}->{v}": str(val) for (u, v), val in receipt.residual_component.items()}
        exact_serial = {f"{u}->{v}": str(val) for (u, v), val in receipt.exact_component.items()}

        h = hashlib.sha256(json.dumps(resid_serial, sort_keys=True).encode()).hexdigest()[:12]
        witness_id = f"WITNESS_RESIDUAL_COB_{h.upper()}"

        declaration = {
            "grounding": "discrete_regime_G",
            "carrier": "fiber_carrier",
            "observer": self.observer_id,
            "primitive_difference": "d_rho",
            "zero_rel": "exact_zero",
            "witness": witness_id,
            "quotient": "quotient_harmonic_circulation",
        }

        payload = {
            "op_letter": "R",
            "step_cost": 1,
            "raw_norm": str(receipt.raw_norm),
            "exact_norm": str(receipt.exact_norm),
            "residual_norm": str(receipt.residual_norm),
            "status": receipt.status,
            "harmonic_residual": resid_serial,
            "exact_component": exact_serial,
            "declaration": declaration,
        }
        body: Dict[str, Any] = {
            "op": "R",
            "locus": locus,
            "cycle_edges": [list(e) for e in cycle_edges],
            "defect": {_edge_key(k): str(v) for k, v in sorted(defect.items())},
            "harmonic_residual": resid_serial,
        }
        if unprojected:
            payload["unprojected_defect"] = unprojected
            body["unprojected_defect"] = unprojected
        digest = canonical_digest(body)
        return DDASolverReceipt(
            solver_type="residual_projection",
            success=True,
            witness_id=witness_id,
            locus=locus,
            carrier_type="fiber_carrier",
            primitive_difference="d_rho",
            raw_norm=receipt.raw_norm,
            residual_norm=receipt.residual_norm,
            payload=payload,
            computation_time_us=t_us,
            error=None,
            witness_digest=digest,
        )

    def build_candidate_proposal(
        self,
        receipt: DDASolverReceipt,
        producer_id: str = "solver_coupled_agent",
    ) -> CandidateProposal:
        """Construct a conformant CandidateProposal from a solver receipt."""
        return CandidateProposal(
            producer_id=producer_id,
            locus=receipt.locus,
            carrier_type=receipt.carrier_type,
            primitive_difference=receipt.primitive_difference,
            alleged_witness=receipt.witness_id,
            payload=receipt.payload,
            status="proposed_only",
            authority_effect="None",
        )
