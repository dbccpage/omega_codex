#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Emit a committed machine receipt for the d=10 full single-qudit Clifford census.

Reuses the enumeration in ``d10_census_verify`` (no re-derivation) and records the
group orders, the unitary/antiunitary fixer counts, the surviving antiunitary
involution K, K^2, and its real fixed-locus dimension as a JSON receipt -- matching
the receipt discipline of ``evidence/d10_phase_a_460_20260620.json``.

Evidence only. A Clifford stabilizer census is not a closed-form proof and not a
MUB(10) existence or nonexistence theorem.
"""
import hashlib
import json
import pathlib
import sys
from datetime import datetime, timezone

sys.path.insert(0, ".")

import numpy as np  # noqa: E402
import mpmath as mp  # noqa: E402

import d10_census_verify as cv  # noqa: E402


def sha256(path: str) -> str:
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def main() -> None:
    v, f0, resid = cv.hi_prec_vstar()
    vc = v.conj()
    Cq = cv.qubit_clifford()
    Cv = cv.quint_clifford()

    tol = 1e-9
    unitary, antiunitary = [], []
    for iq, Q in enumerate(Cq):
        for iv, V in enumerate(Cv):
            U = np.kron(Q, V)
            au = abs(np.vdot(v, U @ v))
            if abs(au - 1) < tol and abs(abs(np.trace(U)) / 10 - 1) >= 1e-6:
                unitary.append((iq, iv))
            aa = abs(np.vdot(v, U @ vc))
            if abs(aa - 1) < tol:
                antiunitary.append((iq, iv, float(aa)))

    survivors = []
    for iq, iv, aa in antiunitary:
        U = np.kron(Cq[iq], Cv[iv])
        # Antiunitary K acts as x -> U conj(x); K^2(x) = U conj(U) x.
        k2_resid = float(np.linalg.norm(U @ U.conj() - np.eye(10)))
        # Real 20x20 matrix of K on C^10 ~= R^20, x = a + i b.
        ur, ui = U.real, U.imag
        m_real = np.block([[ur, ui], [ui, -ur]])
        sing = np.linalg.svd(m_real - np.eye(20), compute_uv=False)
        loc_dim = int(np.sum(sing < 1e-6))
        survivors.append(
            {
                "cl2_index": iq,
                "cl5_index": iv,
                "antiunitary_alignment": aa,
                "U_is_scalar_times_I": bool(abs(abs(np.trace(U)) / 10 - 1) < 1e-6),
                "K_squared_residual_from_I": k2_resid,
                "K_squared_is_identity": bool(k2_resid < 1e-9),
                "real_fixed_locus_dim": loc_dim,
                "ambient_real_dim": 20,
            }
        )

    receipt = {
        "schema": "invariant_systems_extension.d10_clifford_census.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "description": (
            "Full single-qudit Cl(2)xCl(5) Clifford census of the d=10 wall "
            "maximizer v*, decided with a high-precision v*."
        ),
        "dimension": 10,
        "vstar_dps": mp.mp.dps,
        "vstar_feasibility_f": f0,
        "vstar_stationarity_residual": mp.nstr(resid, 6),
        "tolerance": tol,
        "group_orders": {"Cl2": len(Cq), "Cl5": len(Cv), "total": len(Cq) * len(Cv)},
        "nontrivial_unitary_fixers": len(unitary),
        "antiunitary_fixers": len(antiunitary),
        "survivors": survivors,
        "stabilizer": (
            "Z/2 = {I, K}" if (len(unitary) == 0 and len(antiunitary) == 1) else "see counts"
        ),
        "claim_id": "MUB-F-E2",
        "authority_effect": "None",
        "nonclaims": [
            "Evidence only; not a closed-form proof.",
            "A Clifford stabilizer census is not ZeroRel and not a MUB(10) "
            "existence or nonexistence theorem.",
        ],
        "inputs": {
            "d10_census_verify.py": sha256("d10_census_verify.py"),
            "d10_phase_a.py": sha256("d10_phase_a.py"),
            "d10_full_clifford_census.py": sha256("d10_full_clifford_census.py"),
        },
    }

    out = pathlib.Path("evidence/d10_clifford_census_20260728.json")
    out.parent.mkdir(exist_ok=True)
    # newline="\n": the receipt is hash-pinned in the Rust artifact manifest, so
    # it must be byte-identical across platforms (no CRLF translation).
    out.write_text(json.dumps(receipt, indent=2) + "\n", newline="\n")
    print("wrote", out)
    print(
        json.dumps(
            {k: receipt[k] for k in ("nontrivial_unitary_fixers", "antiunitary_fixers", "survivors", "stabilizer")},
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
