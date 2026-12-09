"""The bounded PR carrier must not turn a removable defect into a clean audit."""

import hashlib
from fractions import Fraction

import pytest

from anomalon.omega_engine.operations.use_cases.symbol_game_runner.pr_cochain_audit import audit_sources
from anomalon.omega_engine.operations.use_cases.symbol_game_runner.symbol_game_runner_use_case import (
    SymbolGameRunnerUseCase,
)
from anomalon.omega_engine.pfp.domain.value_objects.functional_receipt import FunctionalReceipt
from anomalon.omega_engine.pfp.functional_boundary import RustFunctionalRequired


class RecordingPort:
    def __init__(self):
        self.calls = []

    def evaluate(self, d0, d1, residual):
        self.calls.append((d0, d1, residual))
        return FunctionalReceipt(
            input_digest="a" * 64,
            phi1=Fraction(0),
            gamma2=Fraction(0),
            diagnostic_class="ExactRepair",
            dual_witness=tuple(Fraction(0) for _ in residual),
            primal_residual=tuple(Fraction(0) for _ in residual),
            second_stage_repairs="none",
        )


def test_clean_audit_binds_sources_and_persisted_evidence(tmp_path):
    port = RecordingPort()
    sources = {
        "pkg.infrastructure.adapter": "import pkg.domain.model\n",
        "pkg.domain.model": "x = 1\n",
    }
    first = audit_sources(sources, "diff", port, tmp_path)
    assert first["terminal_status"] == "EXACT_REPAIR"
    assert first["authority_effect"] == "None"
    trace = tmp_path / ("cochain-" + first["evidence_sha256"] + ".json")
    assert hashlib.sha256(trace.read_bytes()).hexdigest() == first["evidence_sha256"]
    assert (
        first["evidence"]["sources"]["pkg.domain.model"] == hashlib.sha256(b"x = 1\n").hexdigest()
    )
    sources["pkg.domain.model"] = "x = 2\n"
    second = audit_sources(sources, "diff", port, None)
    assert second["evidence_sha256"] != first["evidence_sha256"]
    assert all(
        type(value) is Fraction for matrix in port.calls[0][:2] for row in matrix for value in row
    )


def test_gauge_removable_layer_violation_stays_open():
    port = RecordingPort()
    result = audit_sources(
        {
            "pkg.domain.model": "import pkg.infrastructure.adapter\n",
            "pkg.infrastructure.adapter": "x = 1\n",
        },
        "diff",
        port,
        None,
    )
    assert port.calls
    assert result["evidence"]["diagnostic_class"] == "ExactRepair"
    assert result["evidence"]["defects"]
    assert result["terminal_status"] == "OPEN_RESIDUAL"


@pytest.mark.parametrize(
    "sources,reason",
    [
        ({}, "SOURCE_CARRIER_REQUIRED"),
        ({"broken": "def broken("}, "SOURCE_SYNTAX_REFUSED"),
        ({str(i): "" for i in range(257)}, "SOURCE_CARRIER_BUDGET_EXCEEDED"),
        ({"huge": "#" + "x" * 2_000_000}, "SOURCE_CARRIER_BUDGET_EXCEEDED"),
    ],
)
def test_unadmitted_carriers_never_reach_the_native_port(sources, reason):
    port = RecordingPort()
    with pytest.raises(ValueError, match=reason):
        audit_sources(sources, "diff", port, None)
    assert not port.calls


def test_unwired_runner_still_refuses():
    with pytest.raises(RustFunctionalRequired, match="RUST_FUNCTIONAL_REQUIRED"):
        SymbolGameRunnerUseCase().run_pr_diff_audit("diff", source_files={"example": "x = 1\n"})


def test_native_failure_does_not_emit_evidence(tmp_path):
    class Unavailable:
        def evaluate(self, *args):
            raise RuntimeError("host unavailable")

    with pytest.raises(RuntimeError, match="host unavailable"):
        audit_sources({"example": "x = 1\n"}, "diff", Unavailable(), tmp_path)
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize("module_count", [7, 30])
def test_dense_import_carrier_is_refused_before_matrix_allocation(module_count):
    sources = {
        f"pkg.m{i}": "\n".join(f"import pkg.m{j}" for j in range(module_count) if j != i)
        for i in range(module_count)
    }
    port = RecordingPort()
    with pytest.raises(ValueError, match="SOURCE_GEOMETRY_BUDGET_EXCEEDED"):
        audit_sources(sources, "diff", port, None)
    assert not port.calls
