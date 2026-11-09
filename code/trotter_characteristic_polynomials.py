"""Forwarding shim for trotter_characteristic_polynomials.

Satisfies Lean module reference in lean4/WitnessedDifference/TrotterCharPoly.lean:13:
  'The Python module code/trotter_characteristic_polynomials.py is the calculator for those matrices.'
Re-exports canonical implementation from scripts/trotter_characteristic_polynomials.py.

AuthorityEffect: None.
"""
from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

_SCRIPTS_PATH = Path(__file__).resolve().parents[1] / "scripts" / "trotter_characteristic_polynomials.py"

if not _SCRIPTS_PATH.is_file():
    raise FileNotFoundError(f"Canonical Trotter script not found at {_SCRIPTS_PATH}")

_scripts_dir = str(_SCRIPTS_PATH.parent)
if _scripts_dir not in sys.path:
    sys.path.insert(0, _scripts_dir)

try:
    from trotter_characteristic_polynomials import (
        build_trotter_response_matrix,
        characteristic_polynomial,
        closed_form_lambda_stag_m1,
        closed_form_lambda_stag_m2,
        closed_form_lambda_stag_m3,
        compute_exact_response_matrix,
        evaluate_polynomial,
        exact_rational,
        get_car_fock_operators,
        get_fock_car_operators,
        main,
        mat_add,
        mat_eye,
        mat_mul,
        mat_scale,
        mat_sub,
        mat_trace,
        mat_transpose,
        mat_zeros,
        matrix_nullity,
        matrix_nullity_shift,
        matrix_rank,
        trotter_response_matrix,
    )
except ImportError:
    spec = importlib.util.spec_from_file_location("trotter_characteristic_polynomials", _SCRIPTS_PATH)
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load module from {_SCRIPTS_PATH}")
    _mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(_mod)
    globals().update({k: getattr(_mod, k) for k in dir(_mod) if not k.startswith("_")})

__all__ = [
    "exact_rational",
    "mat_zeros",
    "mat_eye",
    "mat_add",
    "mat_sub",
    "mat_scale",
    "mat_mul",
    "mat_trace",
    "mat_transpose",
    "matrix_rank",
    "matrix_nullity",
    "matrix_nullity_shift",
    "get_fock_car_operators",
    "get_car_fock_operators",
    "closed_form_lambda_stag_m1",
    "closed_form_lambda_stag_m2",
    "closed_form_lambda_stag_m3",
    "compute_exact_response_matrix",
    "trotter_response_matrix",
    "build_trotter_response_matrix",
    "characteristic_polynomial",
    "evaluate_polynomial",
    "main",
]

if __name__ == "__main__":
    main()
