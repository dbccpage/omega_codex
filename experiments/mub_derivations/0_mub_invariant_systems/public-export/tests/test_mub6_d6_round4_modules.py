from __future__ import annotations

import importlib
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MUB6_ROOT = REPO_ROOT / "python"
EVIDENCE = REPO_ROOT / "evidence"
if str(MUB6_ROOT) not in sys.path:
    sys.path.insert(0, str(MUB6_ROOT))


def test_local_certificate_full_rigorous_run() -> None:
    # the round-4 theorem artifact: exact rational interval certificate
    from fractions import Fraction

    cert = importlib.import_module("mub6_d6_wall_local_certificate")
    # round 4.1 widened ball: quadrature + Sigma-structure cubic lemma
    # (|f'''| <= 632/5, was 2016/5) => r0 = 111/12640, x3.19 wider than
    # the original 37/13440
    assert cert.CUBIC == Fraction(632, 5)
    assert cert.R0 == 3 * cert.EPS_GAP / cert.CUBIC == Fraction(111, 12640)
    assert cert.main() == 0


def test_local_certificate_evidence_records_round4_1_widening() -> None:
    from fractions import Fraction

    data = json.loads((EVIDENCE / "d6-wall-local-certificate-2026-06-11.json").read_text())
    expected_factor = float(Fraction(111, 12640) / Fraction(37, 13440))

    assert data["schema"] == "invariant_systems.mub6_d6_wall_local_certificate.v2"
    assert "111/12640" in data["theorem"]
    assert data["widening_vs_v1"]["old_r0"] == "37/13440"
    assert data["widening_vs_v1"]["new_r0"] == "111/12640"
    assert abs(data["widening_vs_v1"]["factor"] - expected_factor) < 1e-15
    assert "632/5" in data["ingredients"]["cubic_bound"]
    assert "no_global_upper_bound_statement_outside_the_ball" in data["non_claims"]


def test_interval_arithmetic_primitives() -> None:
    from fractions import Fraction

    cert = importlib.import_module("mub6_d6_wall_local_certificate")
    s2 = cert.iv_sqrt(Fraction(2))
    assert s2.lo * s2.lo <= 2 <= s2.hi * s2.hi
    assert s2.width() < Fraction(1, 10**30)
    z = cert.zeta_iv(6)  # i
    assert z.re.lo <= 0 <= z.re.hi and z.im.lo <= 1 <= z.im.hi


def test_heavy_numeric_modules_compile_and_evidence_exists() -> None:
    import py_compile
    for mod, ev in [
        ("mub6_d6_stabilizer_orbit_census", "d6-stabilizer-orbit-census-2026-06-11.json"),
        ("mub6_d24_aligned_product_room", "d24-aligned-product-room-2026-06-11.json"),
    ]:
        py_compile.compile(str(MUB6_ROOT / f"{mod}.py"), doraise=True)
        data = json.loads((EVIDENCE / ev).read_text())
        assert "non_claims" in data
