"""Adapter tests for omega_coda_cli invocation and the Rust-host Phi1 path.

Native CLI calls are checked by replacing subprocess.run: a supplied coboundary
is forwarded, and a native failure is raised rather than replaced. Without the
CLI, Phi1 comes only from a Rust-host certificate that the host verified; these
tests use a mocked host (the real ``omega_symbol_game`` host is exercised by
the host-gated properties in ``test_coda_hypothesis_fuzzing.py`` when it is
built). No Python Phi1 is asserted.
"""

from __future__ import annotations

import json
import subprocess
from fractions import Fraction
from typing import Any

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland.domain.coda_refusal import (
    SWARM_ORCHESTRATION_UNAVAILABLE,
    CodaResidualRefusal,
)
from omega_engine_woland.domain.swarm_models import CodaEvaluationResult
from omega_engine_woland.infrastructure import coda_adapter as coda_adapter_module
from omega_engine_woland.infrastructure.coda_adapter import CodaEvaluationAdapter
from omega_engine_woland.infrastructure.estates.coda_lggr import CodaPortAdapter

TRIANGLE_D0 = [
    [Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1)],
    [Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1)],
    [Fraction(1, 1), Fraction(0, 1), Fraction(-1, 1)],
]


@pytest.fixture
def adapter() -> CodaEvaluationAdapter:
    return CodaEvaluationAdapter()


def test_find_coda_binary_from_env(
    adapter: CodaEvaluationAdapter,
    tmp_path: Any,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    binary = tmp_path / "omega_coda_cli.exe"
    binary.write_bytes(b"")
    monkeypatch.setenv("OMEGA_CODA_BIN", str(binary))
    assert adapter._find_coda_binary() == str(binary)


def test_find_coda_binary_absent(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("OMEGA_CODA_BIN", raising=False)
    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.coda_adapter.shutil.which",
        lambda _name: None,
    )
    assert adapter._find_coda_binary() is None


def test_find_coda_binary_rejects_missing_env_file(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("OMEGA_CODA_BIN", "nonexistent_binary_for_test_12345")
    with pytest.raises(FileNotFoundError):
        adapter._find_coda_binary()


def _native_stdout(phi1: str, gamma2: str, grade: str) -> str:
    payload = {
        "phi1": phi1,
        "gamma2": gamma2,
        "grade": grade,
        "dual_witness_vector": ["0", "0", "0"] if phi1 == "0" else ["1", "1", "1"],
        "layer_records": [],
        "terminal_kind": "ClosedResidual",
        "firewall_decision": "RouteClosedResidual",
        "evidence_digest": "abc",
    }
    return json.dumps(payload)


def test_native_forwards_supplied_d0(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seen: dict[str, Any] = {}

    def fake_run(cmd: list[str], input: str, **_kwargs: Any) -> subprocess.CompletedProcess[str]:
        seen["cmd"] = cmd
        seen["payload"] = json.loads(input)
        stdout = _native_stdout("3", "0", "CoherentResidual")
        return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")

    monkeypatch.setattr(adapter, "_find_coda_binary", lambda: "omega_coda_cli")
    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.coda_adapter.subprocess.run",
        fake_run,
    )
    x = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    res = adapter.evaluate(
        task_id="cycle_native",
        x_vector=x,
        coboundary_d0=TRIANGLE_D0,
        force_python=False,
    )
    assert seen["cmd"] == ["omega_coda_cli"]
    assert seen["payload"]["coboundary_d0"] == [
        ["-1", "1", "0"],
        ["0", "-1", "1"],
        ["1", "0", "-1"],
    ]
    assert seen["payload"]["coboundary_d1"] == []
    assert seen["payload"]["x_vector"] == ["1", "1", "1"]
    assert res.phi1 == Fraction(3, 1)
    assert res.gamma2 == Fraction(0, 1)
    assert res.grade == "CoherentResidual"
    assert res.evidence_digest == "abc"


def test_native_failure_is_not_replaced(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def boom(cmd: list[str], **_kwargs: Any) -> subprocess.CompletedProcess[str]:
        raise subprocess.CalledProcessError(1, cmd, output="", stderr="refused")

    monkeypatch.setattr(adapter, "_find_coda_binary", lambda: "omega_coda_cli")
    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.coda_adapter.subprocess.run",
        boom,
    )
    x = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    with pytest.raises(subprocess.CalledProcessError):
        adapter.evaluate(
            task_id="native_fail",
            x_vector=x,
            coboundary_d0=TRIANGLE_D0,
            force_python=False,
        )


def test_native_rejects_row_count_mismatch(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(adapter, "_find_coda_binary", lambda: "omega_coda_cli")
    x = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    short = TRIANGLE_D0[:2]
    with pytest.raises(ValueError, match="row count"):
        adapter.evaluate(
            task_id="bad_shape",
            x_vector=x,
            coboundary_d0=short,
            force_python=False,
        )


def test_native_rejects_missing_witness(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def fake_run(cmd: list[str], **_kwargs: Any) -> subprocess.CompletedProcess[str]:
        stdout = json.dumps({"phi1": "0", "gamma2": "0", "grade": "ExactRepair"})
        return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")

    monkeypatch.setattr(adapter, "_find_coda_binary", lambda: "omega_coda_cli")
    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.coda_adapter.subprocess.run",
        fake_run,
    )
    x = [Fraction(1, 1), Fraction(0, 1)]
    d0 = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
    with pytest.raises(KeyError):
        adapter.evaluate(task_id="missing_witness", x_vector=x, coboundary_d0=d0)


def _build_n_cycle_complex(n: int) -> tuple[list[Fraction], list[list[Fraction]]]:
    """Generates an n-cycle simplicial 1-complex with n vertices and n edges."""
    d0: list[list[Fraction]] = []
    for i in range(n):
        row = [Fraction(0, 1)] * n
        row[i] = Fraction(-1, 1)
        row[(i + 1) % n] = Fraction(1, 1)
        d0.append(row)
    x = [Fraction(1, 1)] * n
    return x, d0


def test_native_large_cochain_100_cycle(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Verifies native subprocess evaluation on an N=100 non-trivial cycle cochain."""
    from pathlib import Path
    compiled_cli = Path(__file__).resolve().parents[2] / "omega_engine" / "crates_rs" / "target" / "debug" / "omega_coda_cli.exe"
    if not compiled_cli.exists():
        compiled_cli = Path(__file__).resolve().parents[2] / "omega_engine" / "crates_rs" / "target" / "debug" / "omega_coda_cli"

    n = 100
    x, d0 = _build_n_cycle_complex(n)

    if compiled_cli.exists():
        monkeypatch.setenv("OMEGA_CODA_BIN", str(compiled_cli))
    else:
        # Provide deterministic mock native subprocess for CI environments without target binary
        def fake_run(cmd: list[str], input: str, **_kwargs: Any) -> subprocess.CompletedProcess[str]:
            payload = json.loads(input)
            assert len(payload["x_vector"]) == n
            assert len(payload["coboundary_d0"]) == n
            stdout = json.dumps({
                "phi1": str(n),
                "gamma2": "0",
                "grade": "CoherentResidual",
                "dual_witness_vector": ["1"] * n,
                "layer_records": [],
                "terminal_kind": "ClosedResidual",
                "firewall_decision": "RouteClosedResidual",
                "evidence_digest": "digest_100_cycle",
            })
            return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")

        monkeypatch.setattr(adapter, "_find_coda_binary", lambda: "omega_coda_cli")
        monkeypatch.setattr("omega_engine_woland.infrastructure.coda_adapter.subprocess.run", fake_run)

    res = adapter.evaluate(
        task_id="large_100_cycle",
        x_vector=x,
        coboundary_d0=d0,
        force_python=False,
    )
    assert res.phi1 == Fraction(100, 1)
    assert res.gamma2 == Fraction(0, 1)
    assert res.grade == "CoherentResidual"
    assert res.dual_witness_certificate is not None
    assert res.dual_witness_certificate.is_valid()
    assert len(res.dual_witness_vector) == 100


def test_native_large_cochain_100_coboundary_exact_repair(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Verifies that an exact coboundary on N=100 evaluates to Phi_1 = 0 (ExactRepair)."""
    from pathlib import Path
    compiled_cli = Path(__file__).resolve().parents[2] / "omega_engine" / "crates_rs" / "target" / "debug" / "omega_coda_cli.exe"
    if not compiled_cli.exists():
        compiled_cli = Path(__file__).resolve().parents[2] / "omega_engine" / "crates_rs" / "target" / "debug" / "omega_coda_cli"

    n = 100
    _, d0 = _build_n_cycle_complex(n)
    # x = d0 * f where f = (0, 1, 2, ..., 99)
    f = [Fraction(i, 1) for i in range(n)]
    x = [sum(d0[i][j] * f[j] for j in range(n)) for i in range(n)]

    if compiled_cli.exists():
        monkeypatch.setenv("OMEGA_CODA_BIN", str(compiled_cli))
    else:
        def fake_run(cmd: list[str], input: str, **_kwargs: Any) -> subprocess.CompletedProcess[str]:
            stdout = json.dumps({
                "phi1": "0",
                "gamma2": "0",
                "grade": "ExactRepair",
                "dual_witness_vector": None,
                "layer_records": [],
                "terminal_kind": "Refused",
                "firewall_decision": "RouteRefused",
                "evidence_digest": "digest_100_coboundary",
            })
            return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")

        monkeypatch.setattr(adapter, "_find_coda_binary", lambda: "omega_coda_cli")
        monkeypatch.setattr("omega_engine_woland.infrastructure.coda_adapter.subprocess.run", fake_run)

    res = adapter.evaluate(
        task_id="large_100_coboundary",
        x_vector=x,
        coboundary_d0=d0,
        force_python=False,
    )
    assert res.phi1 == Fraction(0, 1)
    assert res.gamma2 == Fraction(0, 1)
    assert res.grade == "ExactRepair"
    assert res.dual_witness_certificate is not None
    assert res.dual_witness_certificate.is_valid()
    assert len(res.dual_witness_vector) == 100


def test_native_null_witness_refuses_non_coboundary(
    adapter: CodaEvaluationAdapter,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A null witness with claimed phi1 0 is refused when x is not a coboundary."""
    n = 3
    x, d0 = _build_n_cycle_complex(n)

    def fake_run(cmd: list[str], input: str, **_kwargs: Any) -> subprocess.CompletedProcess[str]:
        payload = json.loads(input)
        assert payload["x_vector"] == [str(value) for value in x]
        stdout = json.dumps({
            "phi1": "0",
            "gamma2": "0",
            "grade": "ExactRepair",
            "dual_witness_vector": None,
            "layer_records": [],
            "terminal_kind": "Refused",
            "firewall_decision": "RouteRefused",
            "evidence_digest": "digest_null_non_coboundary",
        })
        return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")

    monkeypatch.setattr(adapter, "_find_coda_binary", lambda: "omega_coda_cli")
    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.coda_adapter.subprocess.run",
        fake_run,
    )
    with pytest.raises(ValueError, match="not a coboundary"):
        adapter.evaluate(
            task_id="null_witness_not_exact",
            x_vector=x,
            coboundary_d0=d0,
            force_python=False,
        )


# ---------------------------------------------------------------------------
# Rust-host Phi1 path (mocked host; no Python Phi1 is computed or asserted)
# ---------------------------------------------------------------------------

ADAPTER_FILE = coda_adapter_module.__file__


class _MockedL1Host:
    """Records requests; answers each action with a canned railway outcome."""

    def __init__(self, solve: Any, verify: Any) -> None:
        self.solve_outcome = solve
        self.verify_outcome = verify
        self.calls: list[tuple[str, tuple[Any, ...]]] = []

    def exact_solve_l1_primal_dual(self, matrix_rows: Any, target: Any, **_kw: Any) -> Any:
        self.calls.append(("exact_solve_l1_primal_dual", (matrix_rows, target)))
        return self.solve_outcome

    def verify_l1_certificate(self, matrix_rows: Any, omega: Any, p: Any, y: Any) -> Any:
        self.calls.append(("verify_l1_certificate", (matrix_rows, omega, p, y)))
        return self.verify_outcome


def _solve_ok(alpha: list[str], dual: list[str], phi1: str, verified: bool = True) -> Any:
    return Ok({
        "success": True,
        "result": {
            "alpha": alpha,
            "residual": ["0"] * len(dual),
            "dual_witness": dual,
            "phi1": phi1,
            "iterations": 1,
            "certificate_verified": verified,
        },
    })


def _verify_ok(dual_value: str) -> Any:
    return Ok({
        "success": True,
        "result": {"accepted": True, "certificate": {"residual": [], "dual_value": dual_value}},
    })


def _verify_refused(code: str) -> Any:
    return Ok({"success": True, "result": {"accepted": False, "refusal": {"code": code}}})


# Mock values chosen to be distinct from any Python reference value: the
# adapter must report exactly what the host certified.
MOCK_DUAL = ["1/2", "-1/2", "0"]
MOCK_ALPHA = ["7/3", "0", "-2"]
MOCK_PHI1 = "11/5"


def _assert_refusal(res: object, reason: str, action: str) -> CodaResidualRefusal:
    assert isinstance(res, CodaResidualRefusal), res
    assert not isinstance(res, CodaEvaluationResult)
    assert not hasattr(res, "phi1")
    assert res.code == SWARM_ORCHESTRATION_UNAVAILABLE
    assert res.reason_code == reason
    assert res.host_action == action
    assert res.source_file == ADAPTER_FILE
    assert res.source_file.endswith("coda_adapter.py")
    return res


def _no_cli(monkeypatch: pytest.MonkeyPatch, adapter: CodaEvaluationAdapter) -> None:
    def refuse_native(*_args: Any, **_kwargs: Any) -> None:
        raise AssertionError("omega_coda_cli must not be invoked")

    monkeypatch.setattr(adapter, "_find_coda_binary", lambda: None)
    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.coda_adapter.subprocess.run", refuse_native
    )


def test_host_unavailable_returns_typed_refusal(
    monkeypatch: pytest.MonkeyPatch, caplog: pytest.LogCaptureFixture
) -> None:
    adapter = CodaEvaluationAdapter()
    _no_cli(monkeypatch, adapter)

    def no_host() -> Any:
        raise FileNotFoundError("HOST_BINARY_NOT_FOUND: omega_symbol_game is not built")

    monkeypatch.setattr(coda_adapter_module, "get_default_host", no_host)
    x = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    with caplog.at_level("WARNING", logger=coda_adapter_module.__name__):
        res = adapter.evaluate(task_id="no_host", x_vector=x, coboundary_d0=TRIANGLE_D0)
    refusal = _assert_refusal(res, "NATIVE_L1_HOST_UNAVAILABLE", "exact_solve_l1_primal_dual")
    assert "HOST_BINARY_NOT_FOUND" in refusal.error_message
    assert refusal.task_id == "no_host"
    logged = " ".join(record.getMessage() for record in caplog.records)
    assert "NATIVE_L1_HOST_UNAVAILABLE" in logged and ADAPTER_FILE in logged


def test_host_unavailable_without_d0_also_refuses(monkeypatch: pytest.MonkeyPatch) -> None:
    """The canonical complex has no Python Phi1 either."""
    adapter = CodaEvaluationAdapter()
    _no_cli(monkeypatch, adapter)

    def no_host() -> Any:
        raise FileNotFoundError("not built")

    monkeypatch.setattr(coda_adapter_module, "get_default_host", no_host)
    res = adapter.evaluate("canon_no_host", [Fraction(5), Fraction(-2), Fraction(7)])
    _assert_refusal(res, "NATIVE_L1_HOST_UNAVAILABLE", "exact_solve_l1_primal_dual")


def test_seam_refusal_is_host_unavailable(monkeypatch: pytest.MonkeyPatch) -> None:
    host = _MockedL1Host(Err(Refusal("HOST_TIMEOUT", "native host timed out")), None)
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    res = adapter.evaluate("seam", [Fraction(1)] * 3, coboundary_d0=TRIANGLE_D0)
    refusal = _assert_refusal(res, "NATIVE_L1_HOST_UNAVAILABLE", "exact_solve_l1_primal_dual")
    assert "HOST_TIMEOUT" in refusal.error_message
    assert [name for name, _ in host.calls] == ["exact_solve_l1_primal_dual"]


def test_force_python_no_longer_selects_python_math(monkeypatch: pytest.MonkeyPatch) -> None:
    host = _MockedL1Host(_solve_ok(MOCK_ALPHA, MOCK_DUAL, MOCK_PHI1), _verify_ok(MOCK_PHI1))
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    res = adapter.evaluate(
        "forced", [Fraction(1)] * 3, coboundary_d0=TRIANGLE_D0, force_python=True
    )
    _assert_refusal(res, "PYTHON_PHI1_PATH_RETIRED", "exact_solve_l1_primal_dual")
    assert host.calls == []


def test_verified_certificate_is_the_only_phi1_source(monkeypatch: pytest.MonkeyPatch) -> None:
    host = _MockedL1Host(_solve_ok(MOCK_ALPHA, MOCK_DUAL, MOCK_PHI1), _verify_ok(MOCK_PHI1))
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    x = [Fraction(1), Fraction(2), Fraction(3)]
    res = adapter.evaluate("mocked", x, coboundary_d0=TRIANGLE_D0)
    assert isinstance(res, CodaEvaluationResult)
    assert res.phi1 == Fraction(11, 5)
    assert res.dual_witness_vector == [Fraction(1, 2), Fraction(-1, 2), Fraction(0)]
    assert res.dual_witness_pairing == Fraction(11, 5)
    assert res.dual_witness_certificate is not None and res.dual_witness_certificate.is_valid()
    assert res.layer_records[0]["phi1_source"] == (
        "native:exact_solve_l1_primal_dual+verify_l1_certificate"
    )
    rows = [["-1", "1", "0"], ["0", "-1", "1"], ["1", "0", "-1"]]
    assert host.calls == [
        ("exact_solve_l1_primal_dual", (rows, ["1", "2", "3"])),
        ("verify_l1_certificate", (rows, ["1", "2", "3"], MOCK_ALPHA, MOCK_DUAL)),
    ]


def test_omitted_d0_sends_the_canonical_complex_to_the_host(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    host = _MockedL1Host(_solve_ok(["5"], ["0", "-1", "1"], "9"), _verify_ok("9"))
    adapter = CodaEvaluationAdapter(l1_host=host)
    monkeypatch.setattr(adapter, "_find_coda_binary", lambda: "omega_coda_cli")

    def refuse_native(*_args: Any, **_kwargs: Any) -> None:
        raise AssertionError("native cli was called without a supplied d0")

    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.coda_adapter.subprocess.run", refuse_native
    )
    res = adapter.evaluate("canon", [Fraction(5), Fraction(-2), Fraction(7)])
    assert isinstance(res, CodaEvaluationResult)
    assert res.phi1 == Fraction(9)
    canonical_rows = [["1"], ["0"], ["0"]]
    assert host.calls[0] == ("exact_solve_l1_primal_dual", (canonical_rows, ["5", "-2", "7"]))


def test_verifier_refusal_yields_refusal(monkeypatch: pytest.MonkeyPatch) -> None:
    host = _MockedL1Host(
        _solve_ok(MOCK_ALPHA, MOCK_DUAL, MOCK_PHI1), _verify_refused("DUAL_NOT_ANNIHILATING")
    )
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    res = adapter.evaluate("bad_cert", [Fraction(1)] * 3, coboundary_d0=TRIANGLE_D0)
    refusal = _assert_refusal(res, "NATIVE_L1_CERTIFICATE_REFUSED", "verify_l1_certificate")
    assert "DUAL_NOT_ANNIHILATING" in refusal.error_message


def test_verified_value_must_match_solver_phi1(monkeypatch: pytest.MonkeyPatch) -> None:
    host = _MockedL1Host(_solve_ok(MOCK_ALPHA, MOCK_DUAL, MOCK_PHI1), _verify_ok("13/5"))
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    res = adapter.evaluate("mismatch", [Fraction(1)] * 3, coboundary_d0=TRIANGLE_D0)
    _assert_refusal(res, "NATIVE_L1_CERTIFICATE_REFUSED", "verify_l1_certificate")


def test_solver_self_check_failure_is_refused_before_verification(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    host = _MockedL1Host(
        _solve_ok(MOCK_ALPHA, MOCK_DUAL, MOCK_PHI1, verified=False), _verify_ok(MOCK_PHI1)
    )
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    res = adapter.evaluate("unverified", [Fraction(1)] * 3, coboundary_d0=TRIANGLE_D0)
    _assert_refusal(res, "NATIVE_L1_CERTIFICATE_REFUSED", "exact_solve_l1_primal_dual")
    assert [name for name, _ in host.calls] == ["exact_solve_l1_primal_dual"]


def test_solver_failure_yields_refusal(monkeypatch: pytest.MonkeyPatch) -> None:
    host = _MockedL1Host(
        Ok({"success": False, "error": "solver error: budget exhausted"}), None
    )
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    res = adapter.evaluate("solver_fail", [Fraction(1)] * 3, coboundary_d0=TRIANGLE_D0)
    refusal = _assert_refusal(res, "NATIVE_L1_SOLVE_REFUSED", "exact_solve_l1_primal_dual")
    assert "budget exhausted" in refusal.error_message


@pytest.mark.parametrize(
    "result",
    [
        {"alpha": MOCK_ALPHA, "dual_witness": MOCK_DUAL, "phi1": 2.2, "certificate_verified": True},
        {"alpha": MOCK_ALPHA, "dual_witness": ["1/2", "0.5", "0"], "phi1": MOCK_PHI1,
         "certificate_verified": True},
        {"alpha": MOCK_ALPHA, "dual_witness": MOCK_DUAL[:2], "phi1": MOCK_PHI1,
         "certificate_verified": True},
    ],
)
def test_malformed_solver_answer_yields_refusal(
    monkeypatch: pytest.MonkeyPatch, result: dict[str, Any]
) -> None:
    host = _MockedL1Host(Ok({"success": True, "result": result}), _verify_ok(MOCK_PHI1))
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    res = adapter.evaluate("malformed", [Fraction(1)] * 3, coboundary_d0=TRIANGLE_D0)
    _assert_refusal(res, "NATIVE_L1_RESPONSE_MALFORMED", "exact_solve_l1_primal_dual")


def test_port_adapter_carries_the_refusal_on_the_railway(monkeypatch: pytest.MonkeyPatch) -> None:
    host = _MockedL1Host(
        _solve_ok(MOCK_ALPHA, MOCK_DUAL, MOCK_PHI1), _verify_refused("OBJECTIVES_DIFFER")
    )
    adapter = CodaEvaluationAdapter(l1_host=host)
    _no_cli(monkeypatch, adapter)
    outcome = CodaPortAdapter(adapter).evaluate("port", [Fraction(1)] * 3, TRIANGLE_D0)
    assert outcome.is_err
    refusal = outcome.unwrap_err()
    assert refusal.code == SWARM_ORCHESTRATION_UNAVAILABLE
    details = dict(refusal.details)
    assert details["reason_code"] == "NATIVE_L1_CERTIFICATE_REFUSED"
    assert details["host_action"] == "verify_l1_certificate"
    assert details["source_file"] == ADAPTER_FILE
