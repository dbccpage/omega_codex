from __future__ import annotations

import json
import math
import py_compile
from decimal import Decimal, localcontext
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[1]
MUB6_ROOT = REPO_ROOT / "python"
EVIDENCE = REPO_ROOT / "evidence"


def _load_evidence(name: str) -> dict:
    return json.loads((EVIDENCE / name).read_text(encoding="utf-8"))


def test_round6_ladder_modules_compile() -> None:
    for module_name in [
        "mub6_t1_wall_study",
        "mub6_d12_d24_closed_form_hunt",
    ]:
        py_compile.compile(str(MUB6_ROOT / f"{module_name}.py"), doraise=True)


def test_t1_wall_closed_form_artifact() -> None:
    data = _load_evidence("t1-wall-study-2026-06-12.json")
    wall = (1163 + 38 * math.sqrt(3)) / 1265
    t0_wall = (88 + 3 * math.sqrt(6)) / 100

    assert data["schema"] == "invariant_systems.mub6_t1_wall_study.v1"
    assert data["closed_form_found"] is True
    assert abs(float(data["mp_stage"]["wall_value_50"]) - wall) < 1e-15
    assert abs(6325 * wall * wall - 11630 * wall + 5329) < 1e-9
    assert data["t0_comparison"]["ordering"] == "W(T1) > W(T0)"
    assert wall - t0_wall > 0.017
    assert abs(data["product_ceiling_question"]["minus_4_over_5"]) < 1e-8


def test_d12_d24_defect_relation_artifact() -> None:
    data = _load_evidence("d12-d24-closed-form-hunt-2026-06-12.json")
    d12 = data["rooms"]["d12_k4"]
    d24 = data["rooms"]["d24_k4"]
    cross = data["cross_room"]
    lift = cross["profile_lift"]

    assert data["schema"] == "invariant_systems.mub6_d12_d24_closed_form_hunt.v1"
    assert data["closed_form_found"] == {"d12_k4": False, "d24_k4": False}
    assert cross["equal_at_1e-50"] is True
    assert cross["defect_ratio_pslq"]["coefficients"] == [-11, 23]
    assert Decimal(cross["defect12_times_11_50"]) == Decimal(cross["defect24_times_23_50"])
    assert Decimal(cross["abs_difference"]) < Decimal("1e-50")
    assert lift["profile_value_relation"] == "d12_value = 2*d24_value"
    assert lift["profile_relation_at_1e-50"] is True
    assert Decimal(lift["profile_max_abs_error"]) < Decimal("3e-51")
    assert lift["multiplicities_double"] is True
    assert lift["schmidt_relation_at_1e-50"] is True
    assert Decimal(lift["schmidt_max_abs_error"]) == 0

    with localcontext() as ctx:
        ctx.prec = 90
        defect12 = Decimal(d12["one_minus_wall_50"])
        defect24 = Decimal(d24["one_minus_wall_50"])
        assert abs(11 * defect12 - 23 * defect24) < Decimal("2e-50")

        profile12 = d12["profile"]["values_50_per_class"]["class0_basis0"]
        profile24 = d24["profile"]["values_50_per_class"]["class0_basis0"]
        assert len(profile12) == len(profile24) == 6
        assert max(
            abs(Decimal(value12) - 2 * Decimal(value24))
            for value12, value24 in zip(profile12, profile24)
        ) < Decimal("3e-51")

    assert d12["profile"]["democratic"] is True
    assert d24["profile"]["democratic"] is True
    assert d12["profile"]["multiplicities_per_basis"] == [[2, 2, 2, 2, 2, 2]] * 4
    assert d24["profile"]["multiplicities_per_basis"] == [[4, 4, 4, 4, 4, 4]] * 4
    assert d12["schmidt"]["eigenvalues_50"] == d24["schmidt"]["eigenvalues_50"]


def test_d10_closed_form_miss_is_not_qutrit_defect_ladder() -> None:
    d10 = _load_evidence("d10-wall-closed-form-hunt-2026-06-11.json")
    d12_d24 = _load_evidence("d12-d24-closed-form-hunt-2026-06-12.json")

    assert d10["schema"] == "invariant_systems.mub6_d10_wall_closed_form_hunt.v1"
    assert d10["closed_form_found"] is False
    assert d10["pslq"]["hits"] == []

    with localcontext() as ctx:
        ctx.prec = 90
        scaled_d10_defect = 9 * Decimal(d10["mp_stage"]["one_minus_wall_50"])
        qutrit_chain_defect = Decimal(d12_d24["cross_room"]["defect12_times_11_50"])
        assert abs(scaled_d10_defect - qutrit_chain_defect) > Decimal("0.04")
