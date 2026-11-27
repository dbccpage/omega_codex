"""Counterexamples from the second PR #591 review. AuthorityEffect: None."""

from __future__ import annotations

import builtins
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest
from gr_l1.application.pipelines.higgs_certificate import generate_certificate
from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.decoherence import DecoherenceFunctional
from gr_l1.domain.presheaf.density_matrix import DensityMatrix
from gr_l1.domain.presheaf.quantum_presheaf import QuantumPresheaf
from gr_l1.domain.solvers.finite_obstruction import (
    FiniteCochainComplex,
    try_analyze_finite_cochain,
)
from gr_l1.entrypoints.run_notebook import execute_notebook
from gr_l1.infrastructure.rust_bridge.regge_4d_receipt import (
    default_regge_4d_receipt_path,
    load_and_verify_regge_4d_receipt,
)


@pytest.mark.parametrize("scale", [Fraction(1, 10**14), Fraction(1, 10**400)])
def test_nonzero_rational_ray_survives_smallness_and_float_underflow(
    tmp_path: Path, scale: Fraction
) -> None:
    # Every C3 coboundary sums to zero; (scale, 0, 0) does not.
    cert = generate_certificate(tmp_path / "small_ray.json", omega_unit=(scale, 0, 0))
    assert cert["ray_classification"] == "nontrivial_homogeneous_ray"
    assert "exact coboundary" not in cert["verdict"]


def _functional(local: DensityMatrix) -> tuple[DecoherenceFunctional, tuple[CausalEvent, ...]]:
    events = (CausalEvent(0), CausalEvent(1))
    causal_set = CausalSet.from_relations(events, ((0, 1),))
    # Direct construction also exercises evaluation independently of assignment adapters.
    presheaf = QuantumPresheaf(causal_set, states=((0, local), (1, local)))
    initial = DensityMatrix.pure_state((1 + 0j, 0j))
    assert initial.is_valid_state()
    return DecoherenceFunctional(presheaf, initial), events


@pytest.mark.parametrize(
    "local",
    [
        DensityMatrix(2, (complex(float("nan")), 0j, 0j, 0j)),
        DensityMatrix(2, (complex(float("inf")), 0j, 0j, 0j)),
        DensityMatrix.pure_state((2 + 0j, 0j)),
        DensityMatrix(2, (-1 + 0j, 0j, 0j, 2 + 0j)),
    ],
)
def test_invalid_local_density_states_refuse_in_all_amplitude_consumers(
    local: DensityMatrix,
) -> None:
    functional, chain = _functional(local)
    assert not local.is_valid_state()
    result = functional.evaluate(chain, chain)
    assert result.is_err() and result.is_refusal()
    assert result.error.code in {"INVALID_DENSITY_MATRIX", "UNNORMALIZED_STATE"}
    for scalar_consumer in (
        lambda: functional.amplitude(chain),
        lambda: functional.born_probability(chain),
        lambda: functional.interference(chain, chain),
        lambda: functional.sorkin_third_order(chain, chain[:1], chain[1:]),
    ):
        with pytest.raises(ValueError):
            scalar_consumer()


def test_valid_local_states_keep_finite_diagonal_weight() -> None:
    functional, chain = _functional(DensityMatrix.maximally_mixed(2))
    result = functional.evaluate(chain, chain)
    assert result.is_ok() and result.value == pytest.approx(0.25 + 0j)
    assert functional.born_probability(chain) == pytest.approx(0.25)


def test_finite_operators_with_overflowing_result_refuse() -> None:
    functional, _ = _functional(DensityMatrix.maximally_mixed(2))
    operators = np.full((2, 2), 1e308, dtype=complex)
    with np.errstate(over="ignore", invalid="ignore"):
        result = functional.evaluate_operators(operators, operators)
    assert result.is_err() and result.is_refusal()
    assert result.error.code == "NON_FINITE_RESULT"


def test_loader_rejects_coordinated_volume_forgery_before_claiming_parity(
    tmp_path: Path,
) -> None:
    data = json.loads(default_regge_4d_receipt_path().read_text(encoding="utf-8"))
    data["orthogonal_pentatope"].update(signed_volume="1/12", volume_squared="1/144")
    target = tmp_path / "forged_volume.json"
    target.write_text(json.dumps(data), encoding="utf-8")
    result = load_and_verify_regge_4d_receipt(target)
    assert result.is_err() and result.is_refusal()
    assert result.error.code == "PARITY_MISMATCH"
    original = load_and_verify_regge_4d_receipt()
    assert original.is_ok()
    assert original.value.orthogonal_pentatope.volume_squared == Fraction(1, 576)


@pytest.mark.parametrize("scalar", ["1/0", "bad"])
def test_malformed_rational_is_a_cochain_refusal(scalar: str) -> None:
    complex_ = FiniteCochainComplex.from_rows((1, 1, 0), ((1,),), ())
    result = try_analyze_finite_cochain(complex_, (scalar,))
    assert result.is_err() and result.is_refusal()
    assert result.error.code == "COCHAIN_ANALYSIS_FAILED"


def _notebook(tmp_path: Path) -> Path:
    nbformat = pytest.importorskip("nbformat")
    target = tmp_path / "arithmetic.ipynb"
    notebook = nbformat.v4.new_notebook(cells=[nbformat.v4.new_code_cell("print(1 + 1)")])
    nbformat.write(notebook, target)
    return target


def test_notebook_executes_with_declared_python_kernel(tmp_path: Path) -> None:
    pytest.importorskip("ipykernel")
    target = _notebook(tmp_path)
    result = execute_notebook(target, timeout=30)
    assert result.is_ok() and result.value == target


def test_notebook_missing_kernel_is_a_typed_refusal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    kernelspec = pytest.importorskip("jupyter_client.kernelspec")
    target = _notebook(tmp_path)

    def no_kernel(*args: object, **kwargs: object) -> None:
        raise kernelspec.NoSuchKernel("python3")

    monkeypatch.setattr(kernelspec.KernelSpecManager, "get_kernel_spec", no_kernel)
    result = execute_notebook(target, timeout=1)
    assert result.is_err() and result.is_refusal()
    assert result.error.code == "MISSING_NOTEBOOK_KERNEL"


def test_notebook_startup_failure_is_a_typed_refusal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    nbclient = pytest.importorskip("nbclient")
    target = _notebook(tmp_path)

    def failed_start(*args: object, **kwargs: object) -> None:
        raise RuntimeError("Kernel died before replying to kernel_info")

    monkeypatch.setattr(nbclient.NotebookClient, "execute", failed_start)
    result = execute_notebook(target, timeout=1)
    assert result.is_err() and result.is_refusal()
    assert result.error.code == "NOTEBOOK_EXECUTION_FAILED"


def test_notebook_missing_optional_packages_is_a_typed_refusal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    target = tmp_path / "existing.ipynb"
    target.write_text("{}", encoding="utf-8")
    real_import = builtins.__import__

    def without_notebooks(name: str, *args: object, **kwargs: object) -> object:
        if name.split(".")[0] in {"nbformat", "nbclient"}:
            raise ImportError("notebook extra is absent")
        return real_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", without_notebooks)
    result = execute_notebook(target)
    assert result.is_err() and result.error.code == "MISSING_NOTEBOOK_RUNNER"
