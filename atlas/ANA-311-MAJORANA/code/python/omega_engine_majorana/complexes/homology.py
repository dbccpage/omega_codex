# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from omega_engine_majorana.core.gf2_matrix import GF2Matrix
from omega_engine_majorana.engines.harmonic import h1_basis


def compute_homology(d0_data: list[list[int]], d1_data: list[list[int]]) -> dict[str, Any]:
    """Compute the homology group and a minimal homology basis for H1 over GF(2)."""
    d0_mat = GF2Matrix(d0_data)
    d1_mat = GF2Matrix(d1_data, cols=d0_mat.rows)
    if any(any(d1_mat.mat_vec_mul(column)) for column in d0_mat.transpose().data):
        raise ValueError("Homology requires D1 * D0 = 0")
    basis = h1_basis(d0_mat.data, d1_mat.data)
    return {
        "rank_D0": len(d0_mat.rref()[1]),
        "rank_D1": len(d1_mat.rref()[1]),
        "dim_C1": d0_mat.rows,
        "dim_H1": basis.dim,
        "basis_H1": basis.generators,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Exact GF(2) homology group and quotient basis reporter"
    )
    parser.add_argument(
        "--carrier",
        type=Path,
        required=True,
        help="Path to JSON file containing the MajoranaParityCarrier",
    )
    args = parser.parse_args()

    try:
        with args.carrier.open("r", encoding="utf-8") as f:
            data = json.load(f)
        
        # Accommodate both direct lists and jsonl structure if loaded from ledger
        if "D0" not in data and isinstance(data, list) and len(data) > 0:
            data = data[0]
            
        if "D0" not in data or "D1" not in data:
            print(json.dumps({"error": "Invalid carrier format. Missing D0 or D1."}, indent=2))
            return 1

        result = compute_homology(data["D0"], data["D1"])
        print(json.dumps(result, indent=2))
        return 0
    except Exception as e:
        print(json.dumps({"error": f"Homology calculation failed: {str(e)}"}, indent=2))
        return 1


if __name__ == "__main__":
    sys.exit(main())
