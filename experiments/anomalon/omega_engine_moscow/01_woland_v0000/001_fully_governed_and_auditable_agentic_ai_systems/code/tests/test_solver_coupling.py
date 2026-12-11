"""
coda_atlas.F004_papers.000_genesis_alpha_program.007_fully_governed_and_auditable_agentic_ai_systems.code.tests.test_solver_coupling

Pytest suite validating the DDA solver toolchain, proposal synthesis,
and comparative benchmark pipeline under offline deterministic conditions.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

import pytest
from dda_solver_tool import DDASolverTool
from solver_coupled_swarm_runner import (
    SolverCoupledSwarmBenchmark,
    get_complex_graph_benchmark_tasks,
)


def test_exact_repair_tool_execution():
    """Verify that DDASolverTool produces an exact potential and verified witness."""
    tool = DDASolverTool()
    vertices = ["v0", "v1", "v2"]
    edges = [("v0", "v1"), ("v1", "v2")]
    defect = {("v0", "v1"): Fraction(3, 2), ("v1", "v2"): Fraction(-1, 2)}

    receipt = tool.solve_exact_repair(vertices, edges, defect)
    assert receipt.success is True
    assert receipt.solver_type == "exact_repair"
    assert receipt.witness_id.startswith("WITNESS_EXACT_RAT_")
    assert receipt.residual_norm == Fraction(0)
    assert "declaration" in receipt.payload
    assert receipt.payload["declaration"]["witness"] == receipt.witness_id


def test_exact_repair_tool_curl_refusal():
    """Verify that non-zero curl defects on cycles are detected and refused by the solver."""
    tool = DDASolverTool()
    vertices = ["c0", "c1", "c2"]
    edges = [("c0", "c1"), ("c1", "c2"), ("c2", "c0")]
    # Non-zero curl: 1 + 1 + 1 = 3 != 0
    defect = {
        ("c0", "c1"): Fraction(1),
        ("c1", "c2"): Fraction(1),
        ("c2", "c0"): Fraction(1),
    }

    receipt = tool.solve_exact_repair(vertices, edges, defect)
    assert receipt.success is False
    assert receipt.error == "REFUSED_NON_ZERO_CURL"


def test_residual_projector_tool_execution():
    """Verify that DDASolverTool projects harmonic circulation on cycles."""
    tool = DDASolverTool()
    cycle_edges = [("c0", "c1"), ("c1", "c2"), ("c2", "c0")]
    defect = {
        ("c0", "c1"): Fraction(2),
        ("c1", "c2"): Fraction(4),
        ("c2", "c0"): Fraction(3),
    }

    receipt = tool.project_residual_circulation(cycle_edges, defect)
    assert receipt.success is True
    assert receipt.solver_type == "residual_projection"
    assert receipt.witness_id.startswith("WITNESS_RESIDUAL_COB_")
    assert receipt.residual_norm == Fraction(9)  # 3 * 3
    assert receipt.payload["status"] == "RESIDUAL_RETAINED"


def test_build_candidate_proposal():
    """Verify construction of CandidateProposal from solver receipt."""
    tool = DDASolverTool()
    vertices = ["a", "b"]
    edges = [("a", "b")]
    defect = {("a", "b"): Fraction(5)}

    receipt = tool.solve_exact_repair(vertices, edges, defect)
    proposal = tool.build_candidate_proposal(receipt, "agent_x")

    assert proposal.producer_id == "agent_x"
    assert proposal.status == "proposed_only"
    assert proposal.authority_effect == "None"
    assert proposal.alleged_witness == receipt.witness_id
    assert proposal.payload["op_letter"] == "E"


@pytest.mark.asyncio
async def test_offline_comparative_benchmark_pipeline():
    """Verify comparative benchmark execution in offline mock mode across 4 complex graphs."""
    tasks = get_complex_graph_benchmark_tasks()
    assert len(tasks) == 4

    benchmark = SolverCoupledSwarmBenchmark(api_key="")  # "" is offline; None reads the env
    summary = await benchmark.execute_benchmark()

    assert summary.total_tasks == 4
    # In mock mode, baseline guesses unverified witness and is refused
    assert summary.baseline_admitted == 0
    assert summary.baseline_refused == 4
    assert summary.baseline_admission_rate_pct == 0.0

    # In mock mode, solver-coupled receives valid witness and commits to tape
    assert summary.coupled_admitted == 4
    assert summary.coupled_refused == 0
    assert summary.coupled_admission_rate_pct == 100.0

    # Verify tape integrity
    assert summary.tape_hash_valid is True
    assert summary.tape_length == 4
