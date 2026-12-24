from __future__ import annotations

import importlib
import json
import py_compile
import sys
from decimal import Decimal
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[1]
MUB6_ROOT = REPO_ROOT / "python"
EVIDENCE = REPO_ROOT / "evidence"
if str(MUB6_ROOT) not in sys.path:
    sys.path.insert(0, str(MUB6_ROOT))


def _assert_round7_receipt(data: dict) -> None:
    assert data["schema"] == "invariant_systems.mub6_round7_profile_lift_algebra.v1"
    assert data["profile_lift"]["profile_relation_at_1e_50"] is True
    assert Decimal(data["profile_lift"]["max_abs_error_d12_minus_2d24"]) < Decimal("3e-51")
    assert data["profile_lift"]["multiplicities_double"] is True
    assert data["profile_lift"]["profile_second_moment_relation"] == "S24 = S12/2"

    assert data["profile_defects"]["d12_k4"]["matches_recorded_defect_at_1e_50"] is True
    assert data["profile_defects"]["d24_k4"]["matches_recorded_defect_at_1e_50"] is True
    assert Decimal(data["profile_defects"]["d12_k4"]["abs_error_vs_recorded_defect"]) < Decimal("1e-50")
    assert Decimal(data["profile_defects"]["d24_k4"]["abs_error_vs_recorded_defect"]) < Decimal("1e-50")

    algebra = data["defect_algebra"]
    assert algebra["defect_ratio_from_lift"] == "11/23"
    assert algebra["scaled_defect_identity"] == "11*(1-W12) = 23*(1-W24)"
    assert Decimal(algebra["scaled_defect_abs_gap"]) < Decimal("2e-50")
    assert algebra["rounded_defect_identity_at_2e_50"] is True
    assert algebra["round6_newton_cross_room_identity_at_1e_50"] is True

    negative = data["negative_control"]
    assert negative["room"] == "d10_k3"
    assert Decimal(negative["abs_gap_vs_qutrit_chain_constant"]) > Decimal("0.04")
    assert negative["not_same_constant_at_1e_2"] is True


def test_round7_profile_lift_algebra_module_builds_receipt() -> None:
    py_compile.compile(str(MUB6_ROOT / "mub6_round7_profile_lift_algebra.py"), doraise=True)
    module = importlib.import_module("mub6_round7_profile_lift_algebra")
    _assert_round7_receipt(module.build_receipt())


def test_round7_profile_lift_algebra_evidence_artifact() -> None:
    data = json.loads((EVIDENCE / "round7-profile-lift-algebra-2026-06-11.json").read_text())
    _assert_round7_receipt(data)
