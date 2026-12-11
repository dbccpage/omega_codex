"""Cross-verification between Lean 4 dual certificate validation and Python research swarm adapter.

Verifies dual witness vector serialization between Lean 4 dual certificate
validation in lean4/simplex/autop/Kernel.lean and the Python research swarm
adapter on a non-trivial H_1 cycle to assert byte-for-byte digest equality.

AuthorityEffect: None.
"""

from __future__ import annotations

import subprocess
from fractions import Fraction
from pathlib import Path

import blake3

from omega_engine_woland.domain.swarm_models import DualWitnessCertificate
from omega_engine_woland.runtime import build_woland_swarm
from omega_engine_woland.use_cases.base_swarm.specializations import RESEARCH_PROFILE_V01
from omega_engine_woland.use_cases.base_swarm.woland_swarm import OmegaEngineWolandSwarm


def test_h1_cycle_dual_witness_cross_verification_with_lean4(tmp_path: Path):
    """Asserts byte-for-byte receipt string and Blake3 digest equality between Lean 4 and Python."""
    # 1. Construct non-trivial H_1 cycle on a 1-skeleton triangle graph (K_3)
    # Vertices: v0, v1, v2
    # Edges: e0=(v0, v1), e1=(v1, v2), e2=(v2, v0)
    # Boundary map d0 : C_1 -> C_0 (vertices x edges)
    # d0(e0) = v1 - v0
    # d0(e1) = v2 - v1
    # d0(e2) = v0 - v2
    coboundary_d0 = [
        [Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1)],   # v0
        [Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1)],   # v1
        [Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1)],   # v2
    ]

    # Non-trivial 1-cycle x = (1, 1, 1)^T
    # d0 @ x = 0 (closed cycle), yet x is not in im(d0^T) -> [x] != 0 in H_1
    x_cycle = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]

    # 2. Evaluate through the research specialisation's CODA port
    research_swarm = build_woland_swarm(
        OmegaEngineWolandSwarm, specialization=RESEARCH_PROFILE_V01, repo_root=tmp_path
    )
    cert_name = "h1_triangle_cycle_witness_k3"

    coda_res = research_swarm.evaluate_coda(
        task_id="h1_bout_k3",
        x_vector=x_cycle,
        coboundary_d0=coboundary_d0,
        coboundary_d1=[],
        cert_name=cert_name,
        binding={"source_id": "h1-triangle-public-carrier-v1", "candidate_id": "cycle-1-1-1",
            "question": "Measure the explicitly supplied rational triangle cochain and verify its dual witness.",
            "operation_id": "woland.coda.finite-triangle.v1", "checker_id": "independent-rational-replay.v1"},
    ).unwrap()

    # 3. Assert mathematical properties of the H_1 cycle
    assert coda_res.grade == "CoherentResidual"
    assert coda_res.phi1 == Fraction(3, 1)
    assert coda_res.gamma2 == Fraction(0, 1)

    py_cert = coda_res.dual_witness_certificate
    assert py_cert is not None
    assert py_cert.is_valid()
    assert py_cert.divergence_free is True
    assert py_cert.linf_bounded is True
    assert py_cert.pairing_saturated is True

    py_receipt_string = py_cert.canonical_receipt_string()
    py_digest = py_cert.receipt_hash()

    assert py_receipt_string == f"DualWitnessCertificate:{cert_name}:true:true:true"

    # 4. Invoke Lean 4 Kernel directly via Lake environment
    lean4_root = Path(__file__).resolve().parents[2] / "lean4"
    cross_verif_lean = lean4_root / "simplex" / "autop" / "CrossVerification.lean"
    assert cross_verif_lean.is_file(), f"Lean cross-verification script missing at {cross_verif_lean}"

    cmd = ["lake", "env", "lean", "--run", str(cross_verif_lean)]
    result = subprocess.run(
        cmd,
        cwd=str(lean4_root),
        capture_output=True,
        text=True,
        check=True,
    )

    stdout = result.stdout.strip()
    lines = stdout.splitlines()
    assert len(lines) >= 2, f"Unexpected Lean output: {stdout}"

    lean_valid_line = lines[0].strip()
    lean_receipt_line = lines[1].strip()

    assert lean_valid_line == "VALID:true"
    assert lean_receipt_line.startswith("RECEIPT:")
    lean_receipt_string = lean_receipt_line[len("RECEIPT:"):].strip()

    # 5. Assert Byte-for-Byte Canonical Receipt String Parity
    assert py_receipt_string == lean_receipt_string, (
        f"Receipt string mismatch!\nPython: {py_receipt_string}\nLean 4: {lean_receipt_string}"
    )

    # 6. Compute Blake3 digest over Lean receipt string and assert digest equality
    lean_hasher = blake3.blake3()
    lean_hasher.update(b"AUTOP_DUAL_WITNESS_V1:")
    lean_hasher.update(lean_receipt_string.encode("utf-8"))
    lean_digest = lean_hasher.hexdigest()

    assert py_digest == lean_digest, (
        f"Cryptographic digest mismatch!\nPython: {py_digest}\nLean 4: {lean_digest}"
    )


def test_invalid_witness_rejection_parity():
    """Asserts that non-divergence-free or unsaturated certificates fail validity checks."""
    # Non-divergence free candidate
    cert_bad_div = DualWitnessCertificate(
        name="bad_div_witness",
        divergence_free=False,
        linf_bounded=True,
        pairing_saturated=True,
    )
    assert not cert_bad_div.is_valid()
    assert cert_bad_div.canonical_receipt_string() == "DualWitnessCertificate:bad_div_witness:false:true:true"

    # Non-saturated pairing candidate
    cert_bad_sat = DualWitnessCertificate(
        name="bad_sat_witness",
        divergence_free=True,
        linf_bounded=True,
        pairing_saturated=False,
    )
    assert not cert_bad_sat.is_valid()
    assert cert_bad_sat.canonical_receipt_string() == "DualWitnessCertificate:bad_sat_witness:true:true:false"
