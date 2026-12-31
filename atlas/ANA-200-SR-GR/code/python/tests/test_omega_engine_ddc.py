"""Tests for gr_l1 DDC (Discrete Deformation Calculus) & cascade subsystem.

AuthorityEffect: None.
"""

import os

import numpy as np
import pytest

from gr_l1.application.ddc.cascade_solver import CascadeSolver, SolverCascadeReceipt
from gr_l1.application.ddc.router import DdcCascadeRouter
from gr_l1.domain.cochain.network import Network
from gr_l1.infrastructure.trace_recorder import DDCTraceRecorder


def test_ddc_cascade_router_tape():
    """Test DdcCascadeRouter Hodge split and tape generation."""
    d0 = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    d1 = np.array([[1.0, 1.0, 1.0]])

    router = DdcCascadeRouter(d0=d0, d1=d1)
    w = np.array([0.5, -0.5, 0.2])

    exact, coexact, harmonic = router.compute_hodge_components(w)
    assert np.allclose(exact + coexact + harmonic, w)
    assert abs(float(exact @ coexact)) < 1e-8
    assert abs(float(exact @ harmonic)) < 1e-8
    assert abs(float(coexact @ harmonic)) < 1e-8

    level, tape, residual = router.route_and_execute(w)
    assert tape == router.tape
    assert tape[0] == "C" and len(tape) > 1
    assert level in {"LEVEL_0_REPAIR", "LEVEL_2_EXTENSION", "HALTED_OBSTRUCTION"}
    if level == "LEVEL_0_REPAIR":
        assert residual == 0.0
    else:
        assert residual > 0.0


def test_ddc_trace_recorder(tmp_path):
    """Test DDCTraceRecorder step logging and trace file emission."""
    recorder = DDCTraceRecorder(trace_dir=str(tmp_path / "ddc_trace"))
    rec = recorder.record_step(
        op_type="FOUNDATION",
        tape_token="E",
        res_before=1.5,
        res_after=1.0,
        metadata={"cycle": "c1"},
    )
    assert rec.operation_type == "FOUNDATION"
    assert rec.tape_token == "E"
    assert rec.delta_residual == 0.5
    assert len(recorder.tape) >= 1
    assert os.path.exists(recorder.trace_dir / "latest_ddc_trace.json")


def test_cascade_solver_execution():
    """Test CascadeSolver hierarchical residual removal loop."""
    nodes = [0, 1, 2, 3]
    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]
    faces = [(0, 1, 2), (0, 1, 3), (1, 2, 3), (2, 0, 3)]
    net = Network(nodes=nodes, edges=edges, faces=faces)
    edge_vals = {(0, 1): 0.4, (1, 2): -0.3, (2, 0): 0.1, (0, 3): 0.0, (1, 3): 0.2, (2, 3): -0.1}

    solver = CascadeSolver(network=net)
    receipt = solver.solve(edge_values=edge_vals, max_lifts=1)

    assert isinstance(receipt, SolverCascadeReceipt)
    assert receipt.terminal_status == "Exact"
    assert receipt.is_solved() is True
    assert receipt.final_residual_size == pytest.approx(0.0, abs=1e-6)
    assert receipt.authority_effect == "None"
