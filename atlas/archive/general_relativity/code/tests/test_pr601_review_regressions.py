"""PR #601 review regression tests covering all seven P2 findings.

AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import importlib.util
import json
import math
import sys
from dataclasses import replace
from pathlib import Path

import pytest
import yaml

from gr_l1.domain.regge.ponzano_regge import (
    evaluate_ponzano_regge_asymptotic,
    evaluate_schlafli_path_bound,
)

_EXP_ROOT = Path(__file__).resolve().parents[2]
_NC_DIR = _EXP_ROOT / "algebraic_quantization_of_gravity_from_the_null_cone"
_SPEC_DIR = _EXP_ROOT / "speculative"


def _load_null_cone_checks():
    name = "_pr601_null_cone_8_checks"
    spec = importlib.util.spec_from_file_location(name, _NC_DIR / "8_checks.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def _load_speculative_pkg():
    if "speculative" in sys.modules:
        return sys.modules["speculative"]
    spec = importlib.util.spec_from_file_location(
        "speculative",
        _SPEC_DIR / "__init__.py",
        submodule_search_locations=[str(_SPEC_DIR)],
    )
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["speculative"] = mod
    spec.loader.exec_module(mod)
    return mod


def _load_build_records():
    name = "_pr601_null_cone_build_records"
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(
        name, _NC_DIR / "scripts" / "build_records.py"
    )
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def test_pr601_finding1a_schlafli_path_exiting_cone_at_t_0_1_rejected() -> None:
    a = [1.14872, 1.40144, 2.70031, 0.54217, 1.94487, 1.42184]
    b = [3.05627, 3.09641, 3.17985, 3.06379, 3.6268, 0.62703]
    with pytest.raises(ValueError, match="leaves the Euclidean positive-volume cone"):
        evaluate_schlafli_path_bound(a, b, math.pi)


def test_pr601_finding1b_invalid_face_triangle_with_pos_cm_det_rejected() -> None:
    bad_lengths = [math.sqrt(s) for s in (4.0, 15.0, 35.0, 3.0, 15.0, 2.0)]
    with pytest.raises(ValueError, match="triangle inequality|Euclidean Gram"):
        evaluate_schlafli_path_bound(bad_lengths, bad_lengths, math.pi)


def test_pr601_finding2_wigner_6j_asymptotic_column_swap_invariance() -> None:
    orig = evaluate_ponzano_regge_asymptotic((10, 12, 14, 16, 18, 20))
    swapped = evaluate_ponzano_regge_asymptotic((12, 10, 14, 18, 16, 20))
    assert orig["exact_6j"] == pytest.approx(swapped["exact_6j"], abs=1e-15)
    assert orig["volume"] == pytest.approx(323.898243690244, rel=1e-9)
    assert swapped["volume"] == pytest.approx(orig["volume"], rel=1e-12)
    assert orig["exterior_asymptotic"] == pytest.approx(-0.004807916170284, abs=1e-11)
    assert swapped["exterior_asymptotic"] == pytest.approx(orig["exterior_asymptotic"], abs=1e-12)


def test_pr601_finding3_active_dag_modification_fails_pydantic_gate() -> None:
    mod = _load_null_cone_checks()
    mut_dag = copy.deepcopy(mod.DAG)
    mut_dag["claims"][0]["says"] += " [unreviewed modification]"
    rows = mod.pydantic_typing_and_staleness(dag_data=mut_dag)
    assert any(not ok for ok, _ in rows)


def test_pr601_finding4_unknown_depends_on_id_rejected_before_hashing() -> None:
    build_typed_payload = _load_build_records().build_typed_payload

    dag = json.loads((_NC_DIR / "2_dag.json").read_text(encoding="utf-8"))
    rec = json.loads(
        (_NC_DIR / "records" / "check_execution_receipt.json").read_text(encoding="utf-8")
    )
    mut_dag = copy.deepcopy(dag)
    for cl in mut_dag["claims"]:
        if cl["id"] == "C7b":
            cl["depends_on"] = list(cl.get("depends_on", [])) + ["C999_unproved_new_term"]
            break
    with pytest.raises(ValueError, match="unknown depends_on"):
        build_typed_payload(mut_dag, receipt=rec)


def test_pr601_finding5_speculative_presheaf_rejects_unassigned_events() -> None:
    spec = _load_speculative_pkg()
    cs_res = spec.CausalSet.build(
        (spec.CausalEvent(0), spec.CausalEvent(1), spec.CausalEvent(2), spec.CausalEvent(3)),
        ((0, 1),),
    )
    assert isinstance(cs_res, spec.Ok)
    ket0 = spec.DensityMatrix.pure_state((1.0, 0.0))
    assert isinstance(ket0, spec.Ok)
    qp = spec.QuantumPresheaf(cs_res.value).assign_state(spec.CausalEvent(0), ket0.value).value
    qp = qp.assign_state(spec.CausalEvent(1), ket0.value).value
    res = spec.run_presheaf_measure_audit(cs_res.value, presheaf=qp)
    assert isinstance(res, spec.Err) and res.error.code == "INCOMPLETE_STATE_ASSIGNMENT"


def test_pr601_finding6_landau_spectral_rg_preserves_caller_stability_bound() -> None:
    spec = _load_speculative_pkg()
    obs = spec.evaluate_observer_stability(stability_bound=10.0, max_correction_budget=0)
    assert isinstance(obs, spec.Ok)
    assert obs.value.stability_bound == 10.0
    gate = spec.landau_spectral_rg_receipt(obs_receipt=obs.value)
    assert gate.passed and gate.tolerance == 10.0

    forged = replace(obs.value, stability_bound=0.5, post_repair_l1_within_bound=True)
    forged_gate = spec.landau_spectral_rg_receipt(obs_receipt=forged)
    assert not forged_gate.passed


def test_pr601_finding7_swapped_citation_occurrence_location_caught() -> None:
    mod = _load_null_cone_checks()
    ledger = yaml.safe_load(
        (_NC_DIR / "records" / "reference_ledger.yaml").read_text(encoding="utf-8")
    )
    units_text = (_NC_DIR / "records" / "source_units.jsonl").read_text(encoding="utf-8")
    units = [
        json.loads(ln)
        for ln in units_text.splitlines()
        if ln.strip()
    ]
    mut_ledger = copy.deepcopy(ledger)
    for occ in mut_ledger["citation_occurrences"]:
        if occ.get("id") == "cit_0084":
            occ["source_unit_id"] = "page_002_line_088"
            occ["page_number"] = 2
            break
    rows = mod.reference_ledger_bidirectional(ledger_data=mut_ledger, units_rows=units)
    assert any(not ok for ok, _ in rows)
