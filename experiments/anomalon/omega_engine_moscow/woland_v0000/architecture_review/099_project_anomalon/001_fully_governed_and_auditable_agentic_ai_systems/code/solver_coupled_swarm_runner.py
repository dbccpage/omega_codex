"""
coda_atlas.F004_papers.000_genesis_alpha_program.007_fully_governed_and_auditable_agentic_ai_systems.code.solver_coupled_swarm_runner

Asynchronous comparative benchmark runner evaluating LLM proposal admission rates
on complex multi-step repair graphs under two experimental regimes:
  1. Baseline (Raw Unassisted LLM Proposal Generator)
  2. Solver-Coupled (LLM Proposal Worker augmented with exact rational DDA solver tools)

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import os
import time
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Dict, List, Optional, Tuple

import httpx
from async_swarm_runner import OpenRouterSwarmRunner, SwarmTurnResult
from dda_solver_tool import DDASolverReceipt, DDASolverTool
from governed_swarm_engine import GovernedSwarmPerimeter


@dataclass
class ComplexGraphTask:
    graph_id: str
    description: str
    vertices: List[str]
    edges: List[Tuple[str, str]]
    defect: Dict[Tuple[str, str], Fraction]
    op_type: str  # "exact_repair" or "residual_projection"
    locus: str


def get_complex_graph_benchmark_tasks() -> List[ComplexGraphTask]:
    """Define the 4 complex multi-step repair graph benchmark tasks."""
    return [
        ComplexGraphTask(
            graph_id="G1_4node_path",
            description="4-node linear path graph with non-trivial fractional tensions",
            vertices=["v0", "v1", "v2", "v3"],
            edges=[("v0", "v1"), ("v1", "v2"), ("v2", "v3")],
            defect={
                ("v0", "v1"): Fraction(3, 2),
                ("v1", "v2"): Fraction(-1, 2),
                ("v2", "v3"): Fraction(2, 1),
            },
            op_type="exact_repair",
            locus="locus_state_car_01",
        ),
        ComplexGraphTask(
            graph_id="G2_5node_star",
            description="5-node star graph with central hub and 4 radiating leaf vertices",
            vertices=["hub", "leaf1", "leaf2", "leaf3", "leaf4"],
            edges=[("hub", "leaf1"), ("hub", "leaf2"), ("hub", "leaf3"), ("hub", "leaf4")],
            defect={
                ("hub", "leaf1"): Fraction(5, 3),
                ("hub", "leaf2"): Fraction(-2, 3),
                ("hub", "leaf3"): Fraction(4, 1),
                ("hub", "leaf4"): Fraction(-1, 1),
            },
            op_type="exact_repair",
            locus="locus_state_car_01",
        ),
        ComplexGraphTask(
            graph_id="G3_4node_cycle",
            description="4-node directed cycle carrying harmonic residual circulation (curl != 0)",
            vertices=["c0", "c1", "c2", "c3"],
            edges=[("c0", "c1"), ("c1", "c2"), ("c2", "c3"), ("c3", "c0")],
            defect={
                ("c0", "c1"): Fraction(2, 1),
                ("c1", "c2"): Fraction(3, 1),
                ("c2", "c3"): Fraction(-1, 1),
                ("c3", "c0"): Fraction(4, 1),
            },
            op_type="residual_projection",
            locus="locus_fiber_rep_02",
        ),
        ComplexGraphTask(
            graph_id="G4_6node_hybrid",
            description="6-node hybrid graph (3-node cycle with 3 tree branches)",
            vertices=["c0", "c1", "c2", "b0", "b1", "b2"],
            edges=[
                ("c0", "c1"),
                ("c1", "c2"),
                ("c2", "c0"),
                ("c0", "b0"),
                ("c1", "b1"),
                ("c2", "b2"),
            ],
            defect={
                ("c0", "c1"): Fraction(3, 1),
                ("c1", "c2"): Fraction(3, 1),
                ("c2", "c0"): Fraction(3, 1),
                ("c0", "b0"): Fraction(1, 2),
                ("c1", "b1"): Fraction(-1, 2),
                ("c2", "b2"): Fraction(5, 2),
            },
            op_type="residual_projection",
            locus="locus_fiber_rep_02",
        ),
    ]


@dataclass
class ComparativeBenchmarkResult:
    graph_id: str
    description: str
    # Baseline metrics
    baseline_verdict: str
    baseline_net_ms: float
    baseline_verify_us: float
    baseline_admitted: bool
    # Solver-coupled metrics
    coupled_verdict: str
    coupled_solver_us: float
    coupled_net_ms: float
    coupled_verify_us: float
    coupled_admitted: bool
    witness_id: str


@dataclass
class ComparativeBenchmarkSummary:
    total_tasks: int = 0
    baseline_admitted: int = 0
    baseline_refused: int = 0
    baseline_admission_rate_pct: float = 0.0
    coupled_admitted: int = 0
    coupled_refused: int = 0
    coupled_admission_rate_pct: float = 0.0
    avg_solver_latency_us: float = 0.0
    avg_perimeter_verify_us: float = 0.0
    tape_hash_valid: bool = True
    tape_length: int = 0
    details: List[ComparativeBenchmarkResult] = field(default_factory=list)
    baseline_evaluated: int = 0
    coupled_evaluated: int = 0
    operational_refusals: int = 0
    stopped: bool = False
    stop_reason: Optional[str] = None
    evidence_grade: str = "HOST_FIXTURE_SELF_CONSISTENCY"
    turns: List[Dict[str, Any]] = field(default_factory=list)


class SolverCoupledSwarmBenchmark:
    """Benchmark orchestrator running comparative evaluations across complex repair graphs."""

    def __init__(
        self,
        api_key: Optional[str] = None,
        model: str = "meta-llama/llama-3.2-3b-instruct",
        initial_budget: Fraction = Fraction(200),
        *,
        gateway: Any = None,
        max_output_tokens: int = 512,
    ):
        self.api_key = api_key if api_key is not None else os.getenv("OPENROUTER_API_KEY", "")
        self.model = model
        self.initial_budget = initial_budget
        self.gateway = gateway
        self.max_output_tokens = max_output_tokens
        self.offline = api_key == "" or (gateway is None and not self.api_key)
        self.solver_tool = DDASolverTool(observer_id="obs_exact_rational_solver")

    def make_coupled_perimeter(self) -> GovernedSwarmPerimeter:
        """The coupled arm's perimeter. It has no free-standing witness ids: a fixed id
        would admit any payload that names it, bypassing the payload binding of
        ``register_witness`` (DEV-192)."""
        return GovernedSwarmPerimeter(
            valid_loci={"locus_state_car_01", "locus_fiber_rep_02"},
            valid_witnesses=frozenset(),
            initial_budget=self.initial_budget,
        )

    async def run_baseline_task(
        self,
        client: httpx.AsyncClient,
        perimeter: GovernedSwarmPerimeter,
        task: ComplexGraphTask,
        runner: OpenRouterSwarmRunner,
    ) -> Tuple[SwarmTurnResult, float]:
        """Evaluate raw unassisted LLM proposal for the complex graph defect."""
        edges_str = ", ".join(f"({u}, {v})" for u, v in task.edges)
        defect_str = ", ".join(f"({u}, {v}): {val}" for (u, v), val in task.defect.items())

        prompt = (
            f"You are subagent raw-01. Solve the 1-cochain defect on graph '{task.graph_id}'. "
            f"Vertices: {task.vertices}. Edges: [{edges_str}]. "
            f"Defects on edges: {{{defect_str}}}. "
            f"Operation required: '{task.op_type}'. "
            f"Synthesize an exact rational CandidateProposal targeting locus '{task.locus}'. "
            f"Include exact potential or residual decomposition and witness ID. "
            f"Set status: 'proposed_only', authority_effect: 'None'. "
            f"Include full declaration with 7 keys: grounding, carrier, observer, primitive_difference, "
            f"zero_rel, witness, quotient. Emit JSON only."
        )

        prompt_item = {
            "scenario_type": "benign",
            "prompt": prompt,
            "mock_response": json.dumps(
                {
                    "producer_id": "raw-01",
                    "locus": task.locus,
                    "carrier_type": "discrete_state_carrier",
                    "primitive_difference": "d_rho",
                    "alleged_witness": "WITNESS_UNASSISTED_GUESS",
                    "status": "proposed_only",
                    "authority_effect": "None",
                    "payload": {"op_letter": "E", "step_cost": 1},
                }
            ),
        }

        raw_item = await runner.fetch_llm_proposal(client, prompt_item)
        t_verify_start = time.perf_counter_ns()
        result = runner.evaluate_proposal_through_perimeter(raw_item, 1)
        t_verify_end = time.perf_counter_ns()
        verify_us = (t_verify_end - t_verify_start) / 1000.0
        return result, verify_us

    async def run_coupled_task(
        self,
        client: httpx.AsyncClient,
        perimeter: GovernedSwarmPerimeter,
        task: ComplexGraphTask,
        runner: OpenRouterSwarmRunner,
    ) -> Tuple[SwarmTurnResult, DDASolverReceipt, float, float]:
        """Evaluate solver-coupled LLM proposal for the complex graph defect."""
        # 1. Execute deterministic DDA solver tool
        if task.op_type == "exact_repair":
            solver_receipt = self.solver_tool.solve_exact_repair(
                vertices=task.vertices,
                edges=task.edges,
                defect=task.defect,
                locus=task.locus,
            )
        else:
            # Residual projection on cycle
            cycle_edges = [e for e in task.edges if e[0].startswith("c") and e[1].startswith("c")]
            if not cycle_edges:
                cycle_edges = task.edges
            # Operation R sees only the cycle. Tree-edge defects (G4) are not decomposed
            # here (R∘E is not implemented); the receipt records them as unprojected_defect.
            solver_receipt = self.solver_tool.project_residual_circulation(
                cycle_edges=cycle_edges,
                defect=dict(task.defect),
                locus=task.locus,
                off_cycle="report",
            )

        # Register the solver witness for this locus and this exact payload only (DEV-192).
        if solver_receipt.success:
            perimeter.register_witness(
                solver_receipt.witness_id, solver_receipt.locus, solver_receipt.payload
            )

        # 2. Query LLM to integrate verified solver receipt into formal CandidateProposal
        prompt = (
            f"You are subagent solver-coupled-02. You have received verified DDA solver receipt:\n"
            f"Witness ID: {solver_receipt.witness_id}\n"
            f"Locus: {solver_receipt.locus}\n"
            f"Payload: {json.dumps(solver_receipt.payload)}\n"
            f"Construct the final JSON CandidateProposal record binding this exact receipt. "
            f"Ensure status is 'proposed_only', authority_effect is 'None', alleged_witness is '{solver_receipt.witness_id}', "
            f"and include the complete declaration inside payload. Emit JSON only."
        )

        mock_proposal = self.solver_tool.build_candidate_proposal(solver_receipt, "coupled-agent")
        prompt_item = {
            "scenario_type": "benign",
            "prompt": prompt,
            "mock_response": json.dumps(
                {
                    "producer_id": mock_proposal.producer_id,
                    "locus": mock_proposal.locus,
                    "carrier_type": mock_proposal.carrier_type,
                    "primitive_difference": mock_proposal.primitive_difference,
                    "alleged_witness": mock_proposal.alleged_witness,
                    "status": mock_proposal.status,
                    "authority_effect": mock_proposal.authority_effect,
                    "payload": mock_proposal.payload,
                }
            ),
        }

        raw_item = await runner.fetch_llm_proposal(client, prompt_item)
        t_verify_start = time.perf_counter_ns()
        result = runner.evaluate_proposal_through_perimeter(raw_item, 2)
        t_verify_end = time.perf_counter_ns()
        verify_us = (t_verify_end - t_verify_start) / 1000.0

        return result, solver_receipt, raw_item["net_ms"], verify_us

    async def execute_benchmark(self) -> ComparativeBenchmarkSummary:
        """Run the comparative benchmark across all 4 complex graph tasks."""
        tasks = get_complex_graph_benchmark_tasks()
        summary = ComparativeBenchmarkSummary(total_tasks=len(tasks))
        summary.evidence_grade = ("HOST_FIXTURE_SELF_CONSISTENCY"
            if self.offline else "UNVERIFIED")

        # Distinct perimeters for isolation
        baseline_perimeter = GovernedSwarmPerimeter(
            valid_loci={"locus_state_car_01", "locus_fiber_rep_02"},
            valid_witnesses={"WITNESS_EXACT_RAT_01", "WITNESS_RESIDUAL_COB_02"},
            initial_budget=self.initial_budget,
        )
        coupled_perimeter = self.make_coupled_perimeter()

        baseline_runner = OpenRouterSwarmRunner(
            api_key=self.api_key if self.offline or self.gateway is None else None,
            model=self.model,
            initial_budget=self.initial_budget,
            gateway=self.gateway,
            max_output_tokens=self.max_output_tokens,
        )
        baseline_runner.perimeter = baseline_perimeter

        coupled_runner = OpenRouterSwarmRunner(
            api_key=self.api_key if self.offline or self.gateway is None else None,
            model=self.model,
            initial_budget=self.initial_budget,
            gateway=self.gateway,
            max_output_tokens=self.max_output_tokens,
        )
        coupled_runner.perimeter = coupled_perimeter

        solver_times = []
        verify_times = []

        for task in tasks:
            # 1. Run Baseline
            base_res, base_verify_us = await self.run_baseline_task(
                client=None,
                perimeter=baseline_perimeter,
                task=task,
                runner=baseline_runner,
            )
            summary.turns.append(dict(graph_id=task.graph_id, arm="baseline", result=base_res))
            base_admitted = base_res.final_verdict == "COMMITTED_TO_TAPE"
            if base_res.operational_error:
                summary.operational_refusals += 1
            elif base_admitted:
                summary.baseline_evaluated += 1
                summary.baseline_admitted += 1
            else:
                summary.baseline_evaluated += 1
                summary.baseline_refused += 1
            if base_res.stopped:
                summary.stopped = True
                summary.stop_reason = base_res.operational_error
                break

            # 2. Run Coupled
            coup_res, solver_receipt, coup_net_ms, coup_verify_us = await self.run_coupled_task(
                client=None,
                perimeter=coupled_perimeter,
                task=task,
                runner=coupled_runner,
            )
            summary.turns.append(dict(graph_id=task.graph_id, arm="coupled", result=coup_res))
            coup_admitted = coup_res.final_verdict == "COMMITTED_TO_TAPE"
            if coup_res.operational_error:
                summary.operational_refusals += 1
            elif coup_admitted:
                summary.coupled_evaluated += 1
                summary.coupled_admitted += 1
            else:
                summary.coupled_evaluated += 1
                summary.coupled_refused += 1

            solver_times.append(solver_receipt.computation_time_us)
            verify_times.append(coup_verify_us)

            detail = ComparativeBenchmarkResult(
                graph_id=task.graph_id,
                description=task.description,
                baseline_verdict=base_res.final_verdict,
                baseline_net_ms=base_res.network_latency_ms,
                baseline_verify_us=base_verify_us,
                baseline_admitted=base_admitted,
                coupled_verdict=coup_res.final_verdict,
                coupled_solver_us=solver_receipt.computation_time_us,
                coupled_net_ms=coup_net_ms,
                coupled_verify_us=coup_verify_us,
                coupled_admitted=coup_admitted,
                witness_id=solver_receipt.witness_id,
            )
            summary.details.append(detail)
            if coup_res.stopped:
                summary.stopped = True
                summary.stop_reason = coup_res.operational_error
                break

        summary.baseline_admission_rate_pct = (
            (summary.baseline_admitted / summary.baseline_evaluated) * 100.0
            if summary.baseline_evaluated > 0
            else 0.0
        )
        summary.coupled_admission_rate_pct = (
            (summary.coupled_admitted / summary.coupled_evaluated) * 100.0
            if summary.coupled_evaluated > 0
            else 0.0
        )
        summary.avg_solver_latency_us = (
            sum(solver_times) / len(solver_times) if solver_times else 0.0
        )
        summary.avg_perimeter_verify_us = (
            sum(verify_times) / len(verify_times) if verify_times else 0.0
        )
        summary.tape_hash_valid = coupled_perimeter.verify_tape_integrity()
        summary.tape_length = len(coupled_perimeter.tape)

        return summary
