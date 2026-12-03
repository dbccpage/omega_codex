"""Regression tests for the RH-CONTINUUM-PRICE packet.

AuthorityEffect: None.

Three things must not be quietly lost:

1. The cycle-10 archimedean tail formula R8. Two receipts (C026, C033) recorded a
   value for it; if the formula ever drifts, those receipts stop meaning what they
   say.

2. The cycle-41 finding that ten Gram rows in cycles 36-38 sit below their own
   archimedean truncation floor. Those three cycles supply the numerical support
   cited by A3-pivot, KR-B1a and obstructions G4/G5. If someone re-runs them at a
   larger T0 the finding should change -- but it must change by regenerating the
   audit, not by the finding evaporating unnoticed.

3. The cycle-43 discharge, which paid that price and found the collapse survives:
   lambda_min moves by at most 0.43% once the tail is computed rather than bounded.
   The controls that make that readable -- bit-identical low band, bitwise-identical
   vectorised phi, converged high-band quadrature -- are asserted alongside it,
   because the conclusion is only worth what they are.

None of these tests asserts anything about RH, and none asserts that any Gram
matrix is wrong.
"""

from __future__ import annotations

import importlib.util
import json
import math
from pathlib import Path

import pytest

PLAYPEN = Path(__file__).resolve().parents[1]
EXP = PLAYPEN / "experiments"
AUDIT_SRC = EXP / "exp_c041_continuum_price_tail_audit.py"
AUDIT_RECEIPT = EXP / "exp_c041_continuum_price_tail_audit_result.json"
HS_RECEIPT = EXP / "exp_c042_hs_continuity_constants_result.json"
WORK_ORDER = PLAYPEN / "RH_CONTINUUM_WORK_ORDER_20260905.md"


def _load_audit_module():
    """Import the audit script without executing its main()."""
    spec = importlib.util.spec_from_file_location("_c041_audit", AUDIT_SRC)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_r8_formula_reproduces_the_value_recorded_in_c026_and_c033() -> None:
    """The tail bound in two paid receipts must be reproducible from the formula.

    Both were assembled at h = 0.29706..., T0 = 200, and both stored R_T0. If R8
    here disagrees, either the formula drifted or those receipts are stale.
    """
    audit = _load_audit_module()
    for name, geom_path in (
        ("exp_c026_simpson_g64_cert_result.json", ("config", "geometry")),
        ("exp_c033_origin_g64_cert_result.json", ("geometry",)),
    ):
        blob = json.loads((EXP / name).read_text(encoding="utf-8"))["result"]
        node = blob
        for key in geom_path:
            node = node[key]
        recorded = blob["config"]["R_T0"] if "config" in blob else blob["R_T0"]
        recomputed = audit.r8(node["h"], node["T0"])
        assert recomputed == pytest.approx(recorded, rel=1e-12), (
            f"{name}: R8({node['h']}, {node['T0']}) = {recomputed} but the receipt "
            f"recorded {recorded}"
        )


def test_r8_requires_T0_above_t_star_on_every_audited_row() -> None:
    """The phi <= K/t^8 envelope is only valid for t >= 2/h.

    A row with T0 < t_star has a void bound, not a large one, so the audit's
    verdict for it would be meaningless.
    """
    receipt = json.loads(AUDIT_RECEIPT.read_text(encoding="utf-8"))
    for row in receipt["rows"]:
        assert row["envelope_valid_T0_ge_t_star"], row["row"]
        assert row["T0"] >= 2.0 / row["h"]


def test_tail_floor_grows_like_h_to_the_minus_six() -> None:
    """K = 1024 B1^2 / h^6, so halving the mesh multiplies the tail bound by 64.

    This is the whole mechanism of the cycle-41 finding: cycles 36-38 refine the
    mesh, which drives lambda_min down and the truncation bound up at once.
    """
    audit = _load_audit_module()
    h = 0.1
    assert audit.k_tail(h / 2.0) / audit.k_tail(h) == pytest.approx(64.0, rel=1e-12)
    assert audit.r8(h / 2.0, 200.0) / audit.r8(h, 200.0) == pytest.approx(64.0, rel=1e-12)


def test_audit_receipt_still_matches_a_live_recomputation() -> None:
    """Re-derive every audited row and compare against the stored receipt.

    This fails if cycles 36-38 are re-run at a different T0 (which is the point of
    the finding) -- regenerate the audit rather than editing this test.
    """
    audit = _load_audit_module()
    live = {r["row"]: r for r in audit.collect()}
    stored = {r["row"]: r for r in json.loads(AUDIT_RECEIPT.read_text(encoding="utf-8"))["rows"]}
    assert set(live) == set(stored), "audited row set changed; regenerate EXP-C041"
    for name, row in stored.items():
        assert live[name]["lambda_min_reported"] == pytest.approx(
            row["lambda_min_reported"], rel=1e-12
        ), f"{name}: source receipt changed; regenerate EXP-C041"
        assert live[name]["above_tail_floor"] == row["above_tail_floor"], (
            f"{name}: tail-floor verdict changed; regenerate EXP-C041"
        )


def test_cycles_36_38_still_carry_no_tail_term_in_their_own_receipts() -> None:
    """The gap the audit exists to record.

    If one of these three grows an R_T0 term it has been re-run with the tail
    priced -- good -- and the audit and the work order must be updated to say so.
    """
    for name in (
        "exp_c036_b1a_m_scan_n5_result.json",
        "exp_c037_nested_dyadic_g5_result.json",
        "exp_c038_even_cardinal_nested_g5_result.json",
    ):
        text = (EXP / name).read_text(encoding="utf-8")
        assert "R_T0" not in text and "K_tail" not in text, (
            f"{name} now records a tail term -- regenerate EXP-C041 and update "
            f"RH_CONTINUUM_WORK_ORDER_20260905.md section CP-01"
        )


def test_hs_continuity_constants_are_finite_only_above_one_half() -> None:
    """J_s diverges as s -> 1/2+, which is why the window opens at 1/2 and not below."""
    audit_spec = importlib.util.spec_from_file_location(
        "_c042_hs", EXP / "exp_c042_hs_continuity_constants.py"
    )
    assert audit_spec is not None and audit_spec.loader is not None
    hs = importlib.util.module_from_spec(audit_spec)
    audit_spec.loader.exec_module(hs)

    assert hs.j_s(0.5) == math.inf
    assert hs.kappa_s(0.5) == math.inf
    # monotone decreasing in s, and finite above 1/2
    vals = [hs.j_s(s) for s in (0.75, 1.0, 1.5, 2.0)]
    assert all(math.isfinite(v) for v in vals)
    assert vals == sorted(vals, reverse=True)


def test_work_order_keeps_the_fences_it_inherited() -> None:
    """CP-04 proposes a different topology. It must not read as a repair of SL-02a."""
    text = WORK_ORDER.read_text(encoding="utf-8")
    assert "REFUTED_AS_STATED_IN_C2" in text
    assert "CLAIM-RH` is **OPEN**" in text or "`CLAIM-RH` remains **OPEN**" in text
    assert "does not repair it" in text
    # the audit's own limit must stay stated alongside the finding
    assert "crude envelope" in text


def test_price_claims_are_typed_no_bare_proven() -> None:
    """No row of the work order may carry a bare PROVEN."""
    text = WORK_ORDER.read_text(encoding="utf-8")
    for banned in ("PROVEN", "PROVED (RECEIPTED)"):
        assert banned not in text, f"work order contains a bare {banned}"
    receipt = json.loads(HS_RECEIPT.read_text(encoding="utf-8"))
    assert receipt["claim_type"] == "PROOF_CANDIDATE"
    assert "why_not_stronger" in receipt


# --- CP-01 discharge (EXP-C043) ------------------------------------------

C043_RECEIPT = EXP / "exp_c043_retail_36_38_at_T0_2643_result.json"


def _c043() -> dict:
    return json.loads(C043_RECEIPT.read_text(encoding="utf-8"))


def test_c043_low_band_reproduces_cycles_36_38() -> None:
    """The control. Without it a delta could be a re-implementation artifact.

    Scored in absolute terms: lambda_min at the finest mesh is 5.6e-12 on a matrix
    with ||G|| ~ 0.13, so eigenvalue extraction is only good to about
    eps*||G|| = 2.9e-17 and a *relative* threshold would be meaningless there.
    """
    for row in _c043()["rows"]:
        assert row["reproduction_abs_diff"] < 1e-15, (
            f"{row['row']}: reassembled low band drifted from the recorded value by "
            f"{row['reproduction_abs_diff']:.3e}"
        )


def test_c043_vectorised_phi_is_bitwise_identical_to_c030() -> None:
    """The fast path must be the same function, not merely a close one.

    c024.hatg_cos_arr is NOT a valid substitute: it has no origin special case.
    """
    equiv = _c043()["vectorised_phi_equivalence"]
    assert len(equiv) == 16
    for e in equiv:
        assert e["bitwise_identical"], e["row"]
        assert e["max_abs_diff"] == 0.0, e["row"]


def test_c043_high_band_quadrature_converged() -> None:
    """Halving dt on [200,2643] must not move the answer at the scale that matters."""
    worst = max(q["max_abs_high_band_dt_diff"] for q in _c043()["high_band_quadrature_checks"])
    smallest_floor = min(r["tail_floor_at_T0_2643"] for r in _c043()["rows"])
    assert worst < smallest_floor, (
        f"high-band quadrature error {worst:.3e} exceeds the smallest tail floor "
        f"{smallest_floor:.3e}; the added mass is not resolved"
    )


def test_c043_quadrature_check_covers_every_assembled_direction() -> None:
    """The convergence receipt must cover diagonals and polarization pairs."""
    receipt = _c043()
    dimensions = {row["row"]: row["dim"] for row in receipt["rows"]}
    for check in receipt["high_band_quadrature_checks"]:
        dim = dimensions[check["row"]]
        assert check.get("directions_checked") == dim * (dim + 1) // 2


def test_c043_receipt_excludes_wall_clock_timings() -> None:
    """A replayable numerical receipt must not vary with machine timing."""
    for row in _c043()["rows"]:
        assert "elapsed_s" not in row


def test_c043_every_row_clears_its_floor_once_the_tail_is_paid() -> None:
    for row in _c043()["rows"]:
        assert row["above_floor_at_2643"], (
            f"{row['row']}: lambda_min {row['lambda_min_with_tail_T0_2643']:.3e} still "
            f"below floor {row['tail_floor_at_T0_2643']:.3e}"
        )


def test_c043_collapse_is_not_a_truncation_artifact() -> None:
    """The finding CP-01 was run to test.

    If a future change makes the tail materially alter lambda_min, this fails and
    the conclusion in the work order has to be rewritten rather than quietly kept.
    """
    receipt = _c043()
    assert receipt["summary"]["rows_going_non_positive_with_tail"] == 0
    worst = max(
        abs(r["delta_lambda_min"] / r["lambda_min_reassembled_low_band"])
        for r in receipt["rows"]
    )
    assert worst < 0.01, (
        f"paying the tail moved lambda_min by {worst:.2%}; the work order's CP-01 "
        f"conclusion that the collapse is not a truncation artifact needs revisiting"
    )


def test_work_order_records_cp01_as_paid_with_its_limit_stated() -> None:
    text = WORK_ORDER.read_text(encoding="utf-8")
    assert "PAID, 2026-09-05" in text
    # the remaining unpaid tail must stay visible
    assert "tail beyond `2643`" in text
    # and the honest reading of EXP-C041 must not drift into a stronger claim
    assert "uncertified" in text and "never \"probably false\"" in text
