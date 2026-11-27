"""Tests for the self-contained discrete descent engine & cascade solver.

Verifies:
1. Hodge decomposition and execution tape generation in quotient descent router.
2. Stepwise audit trail recording in descent trace recorder.
3. Cascade solver hierarchical residual minimization.
4. Obligation preservation across degree lifts: an unresolved degree-1 obstruction
   must remain in prior_degree_obligations and prevent false is_solved=True.
5. QuotientDescentRouter is DdcCascadeRouter, and DescentTraceRecorder is DDCTraceRecorder.

AuthorityEffect: None.
"""

from __future__ import annotations

import os

import numpy as np
import pytest

from gr_l1.domain.cochain.network import Network
from gr_l1.application.ddc.router import QuotientDescentRouter, DdcCascadeRouter
from gr_l1.infrastructure.trace_recorder import (
    DescentTraceRecorder,
    DDCTraceRecorder,
)
from gr_l1.application.ddc.cascade_solver import CascadeSolver, SolverCascadeReceipt


def test_quotient_descent_router_tape():
    """Test QuotientDescentRouter Hodge split and tape generation."""
    d0 = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    d1 = np.array([[1.0, 1.0, 1.0]])

    router = QuotientDescentRouter(d0=d0, d1=d1)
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


def test_descent_trace_recorder(tmp_path):
    """Test DescentTraceRecorder step logging and trace file emission."""
    recorder = DescentTraceRecorder(trace_dir=str(tmp_path / "descent_trace"))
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


def test_cascade_solver_lift_preserves_prior_degree_obligations():
    """Verify that when a degree-1 obstruction survives a lift, earlier obligations

    are preserved and is_solved() refuses to declare success.
    """
    nodes = [0, 1, 2]
    edges = [(0, 1), (1, 2), (2, 0)]
    faces = []
    net = Network(nodes=nodes, edges=edges, faces=faces)

    solver = CascadeSolver(network=net)
    edge_vals = {(0, 1): 1.0, (1, 2): 1.0, (2, 0): 1.0}
    receipt = solver.solve(edge_values=edge_vals, max_lifts=1)

    assert isinstance(receipt, SolverCascadeReceipt)
    assert receipt.initial_residual_size == pytest.approx(3.0)
    assert receipt.terminal_status == "TYPED_OBSTRUCTION"
    assert receipt.algebraic_class_id is not None
    assert "prior-degree-obligation-unresolved" in receipt.algebraic_class_id
    obligation = receipt.prior_degree_obligations[1]
    assert obligation[0] == pytest.approx(3.0)
    assert obligation[1] == pytest.approx(0.0)
    assert obligation[2] == pytest.approx(3.0)
    assert receipt.is_solved() is False


def test_backward_compatibility_facades():
    """Verify the paired public names are the same classes."""
    d0 = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    d1 = np.array([[1.0, 1.0, 1.0]])

    r_new = QuotientDescentRouter(d0=d0, d1=d1)
    r_old = DdcCascadeRouter(d0=d0, d1=d1)
    assert isinstance(r_new, QuotientDescentRouter)
    assert isinstance(r_old, QuotientDescentRouter)
    assert r_new.__class__ is r_old.__class__

    rec_new = DescentTraceRecorder()
    rec_old = DDCTraceRecorder()
    assert isinstance(rec_new, DescentTraceRecorder)
    assert isinstance(rec_old, DescentTraceRecorder)
    assert rec_new.__class__ is rec_old.__class__
