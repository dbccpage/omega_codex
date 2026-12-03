#!/usr/bin/env python3
"""Hash-bound historical matrix diagnostics, not newly issued certificates.

AuthorityEffect: None. No historical result is overwritten or promoted.
"""
from __future__ import annotations

if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath
    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint
    route_direct_entrypoint(__file__)
import hashlib
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def compute_cert_ladder() -> dict:
    sources = [
        (16, "exp_c024_simpson_g16_assembly_result.json", ("result",)),
        (32, "exp_c025_simpson_g32_cert_result.json", ("result", "configs", "N32_M3")),
        (64, "exp_c026_simpson_g64_cert_result.json", ("result", "config")),
    ]
    rungs = []
    for N, filename, components in sources:
        raw = (ROOT / "experiments" / filename).read_bytes()
        record = json.loads(raw)
        config = record
        for component in components:
            config = config[component]
        # C024 stores the configuration in its outer record, the other two in config.
        config_identity = record if N == 16 else config
        if any(config_identity[key] != value for key, value in (("N", N), ("M", 3), ("d", 4))):
            raise ValueError(f"{filename}: historical configuration mismatch")
        panels = max(int(key) for key in config["assemblies"])
        assembly = config["assemblies"][str(panels)]
        if assembly["n_t"] != panels or panels <= 0 or panels % 2:
            raise ValueError(f"{filename}: invalid historical Simpson panel count")
        matrix = np.asarray(assembly["G"], dtype=float)
        if matrix.shape != (4, 4) or not np.all(np.isfinite(matrix)):
            raise ValueError(f"{filename}: invalid historical matrix")
        if not np.array_equal(matrix, matrix.T):
            raise ValueError(f"{filename}: historical matrix is not symmetric")
        recorded = float(assembly["lambda_min"])
        recomputed = float(np.linalg.eigvalsh(matrix)[0])
        if not math.isfinite(recorded):
            raise ValueError(f"{filename}: nonfinite historical eigenvalue")
        rungs.append({
            "rung": f"G{N}", "N": N, "M": 3, "d": 4,
            "historical_input": f"experiments/{filename}",
            "historical_input_sha256": hashlib.sha256(raw).hexdigest(),
            "historical_matrix_key": ".".join((*components, "assemblies", str(panels), "G")),
            "historical_nt_panels": panels,
            "recorded_float_eigenvalue": recorded,
            "recomputed_float_eigenvalue": recomputed,
            "absolute_replay_difference": abs(recorded - recomputed),
            "matrix_entries_recomputed": False,
            "certified_lambda_min_lower_bound": None,
            "is_positive_definite": None,
            "reviewed_status": "NOT_CERTIFIED",
        })
    return {
        "id": "EXP-C051-CERT-LADDER-REVIEWED",
        "historical_result": "experiments/exp_c051_cert_ladder_result.json",
        "reviewed_status": "NOT_CERTIFIED",
        "claim_type": "HISTORICAL_MATRIX_FLOAT_DIAGNOSTIC",
        "authority_effect": "None", "certificate_authority": False,
        "packet": "RH-CERT-LADDER", "rungs": rungs,
        "all_rungs_certified_psd": False,
        "remaining_obligations": ["recompute and enclose the matrix entries for the stated geometry and actual grid", "bound all non-quadrature arithmetic and the finite quadrature evaluation", "validate the eigensolver residual and total operator perturbation"],
        "withdrawal": "Changing a declared panel count and subtracting an error allowance from rounded historical eigenvalues does not create a new matrix certificate. Hash association identifies the input; it does not validate the historical mathematics.",
    }


def main() -> None:
    data = compute_cert_ladder()
    dest = ROOT / "evidence/reviewed/exp_c051_cert_ladder_result.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(data["reviewed_status"])


if __name__ == "__main__":
    main()
