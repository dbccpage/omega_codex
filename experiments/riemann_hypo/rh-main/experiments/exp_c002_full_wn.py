#!/usr/bin/env python3
"""
Cycle 2: full finite Weil form G_N = H_N + G^infty at N=5, M=2.

AuthorityEffect: None
Exactness: float64 residual H + mpmath spectral W_infty — not interval-certified.
Does NOT certify continuum RH true or false.
"""
from __future__ import annotations

# Command-line execution must pass the disk-authorized SPOE before any body.
if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath

    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint

    route_direct_entrypoint(__file__)

import importlib.util
import json
import math
import sys
from pathlib import Path
from typing import List, Sequence

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

# Load cycle-1 helpers
import exp_c001_finite_wn as c001  # noqa: E402

# Load archimedean module from src/
_spec = importlib.util.spec_from_file_location(
    "archimedean", ROOT / "src" / "archimedean.py"
)
_arch = importlib.util.module_from_spec(_spec)
assert _spec.loader is not None
_spec.loader.exec_module(_arch)


def mat_add(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def build_full_gram(N: int = 5, M: int = 2, T_arch: float = 400.0, n_t: int = 5000):
    L = math.log(N)
    basis = c001.HatBasis(L=L, M=M)
    dim = M + 1

    H, evals_H, meta_list = c001.convolution_basis_matrices(basis, N)
    meta_H = meta_list[0]

    ngrid = 800
    xs = [-L + 2 * L * i / ngrid for i in range(ngrid + 1)]

    def conv_psi(j: int, k: int, x: float) -> float:
        def integrand(y: float) -> float:
            return basis.phi(j, y) * basis.phi(k, y - x)

        return c001.trap_integrate(integrand, -L, L, n=600)

    C = [[None for _ in range(dim)] for _ in range(dim)]
    for j in range(dim):
        for k in range(dim):
            C[j][k] = [conv_psi(j, k, x) for x in xs]

    def F_from_b_on_grid(b: Sequence[float]) -> List[float]:
        vals = []
        for i in range(len(xs)):
            s = 0.0
            for j in range(dim):
                for k in range(dim):
                    s += b[j] * b[k] * C[j][k][i]
            vals.append(s)
        return vals

    def W_of_b(b: Sequence[float]) -> float:
        Fg = F_from_b_on_grid(b)
        return _arch.w_infty_even_grid(xs, Fg, T=T_arch, n_t=n_t)

    Ginf, W_units = _arch.assemble_G_infty_polarization(W_of_b, dim)
    G = mat_add(H, Ginf)
    evals_G = c001.symmetric_eigenvalues(G)
    evals_Ginf = c001.symmetric_eigenvalues(Ginf)

    return {
        "N": N,
        "M": M,
        "L": L,
        "dim": dim,
        "T_arch": T_arch,
        "n_t": n_t,
        "H": H,
        "eigenvalues_H": evals_H,
        "min_eigenvalue_H": min(evals_H),
        "G_infty": Ginf,
        "W_infty_unit_vectors": W_units,
        "eigenvalues_G_infty": evals_Ginf,
        "min_eigenvalue_G_infty": min(evals_Ginf),
        "G": G,
        "eigenvalues_G": evals_G,
        "min_eigenvalue_G": min(evals_G),
        "mangoldt_terms": meta_H["mangoldt_terms"],
    }


def main() -> None:
    print("Building full Gram G=H+G^infty (may take a few minutes)...", flush=True)
    data = build_full_gram(N=5, M=2, T_arch=300.0, n_t=4000)
    minG = data["min_eigenvalue_G"]
    sign = (
        "negative"
        if minG < -1e-9
        else ("positive" if minG > 1e-9 else "near_zero")
    )
    result = {
        "id": "EXP-C002-W5-M2-FULL",
        "cycle": 2,
        "type": "finite_W_N",
        "N": data["N"],
        "M": data["M"],
        "hypothesis": (
            "Full finite Weil matrix G=H+G^infty (arch spectral Psi) at N=5,M=2 "
            "has min eigenvalue as diagnostic of finite positivity including W_infty"
        ),
        "method": (
            "cycle-1 convolution hat model + spectral W_infty via "
            "Psi(t)=Re digamma(1/4+it/2)-log(pi); polarization for G^infty"
        ),
        "result": {
            "eigenvalues_H": data["eigenvalues_H"],
            "min_eigenvalue_H": data["min_eigenvalue_H"],
            "eigenvalues_G_infty": data["eigenvalues_G_infty"],
            "min_eigenvalue_G_infty": data["min_eigenvalue_G_infty"],
            "W_infty_unit_vectors": data["W_infty_unit_vectors"],
            "eigenvalues_G": data["eigenvalues_G"],
            "min_eigenvalue_G": data["min_eigenvalue_G"],
            "sign_G": sign,
            "H": data["H"],
            "G_infty": data["G_infty"],
            "G": data["G"],
            "T_arch": data["T_arch"],
            "n_t": data["n_t"],
            "mangoldt_terms": data["mangoldt_terms"],
        },
        "exactness": "float64_H_plus_mpmath_spectral_W_infty_no_interval_cert",
        "authority": "None",
        "notes": (
            "Full G includes W_infty; still finite discrete model. "
            "Positive lambda_min is NOT RH. Negative would be finite obstruction only "
            "unless continuum admissibility + validated enclosure (not claimed). "
            "Tail R(T) of spectral integral not rigorously bounded (QA-04 open)."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c002_full_wn_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    summary = {
        "min_H": result["result"]["min_eigenvalue_H"],
        "min_Ginf": result["result"]["min_eigenvalue_G_infty"],
        "min_G": result["result"]["min_eigenvalue_G"],
        "sign_G": sign,
        "evals_G": result["result"]["eigenvalues_G"],
        "W_units": result["result"]["W_infty_unit_vectors"],
        "out": str(out),
    }
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
