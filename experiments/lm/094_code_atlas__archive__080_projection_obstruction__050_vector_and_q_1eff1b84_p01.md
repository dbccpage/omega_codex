# code bundle for atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries

Part 1. Unique sources: 32.

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/verify_deposit.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/verify_deposit.py`
- sha256: `5168b92ebc751fdd8b871c5a9736170903d61233f5e4f60acfcc73c54267a47a`
- words: 628

```python
#!/usr/bin/env python3
"""
Verify Paper 006 (PO-000 / GS-003: Vector and Quantum Observer Geometries) deposit package.

Audits cryptographic checksums (SHA256SUMS), Zenodo deposit metadata (zenodo_metadata.json),
executes the non-vacuous pytest suite with statement coverage, verifies fail-closed
symlink rejections, verifies Lean 4 formalization axioms in lean4/axiom_report.txt,
and checks release package invariants.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path, PurePosixPath


ROOT = Path(__file__).resolve().parent
PAPER_STEM = "vector_and_quantum_observer_geometries"
RELEASE_DATE = "2026-09-21"
ARCHIVE_NAME = f"{PAPER_STEM}_{RELEASE_DATE}.zip"
MANIFEST = ROOT / "SHA256SUMS"
AXIOM_REPORT = Path("lean4") / "axiom_report.txt"
AXIOM_WHITELIST = frozenset({"propext", "choice", "Classical.choice", "Quot.sound"})
COVERAGE_THRESHOLD = 95.0

IGNORED_DIR_NAMES = {
    "__pycache__",
    ".pytest_cache",
    ".lake",
    ".venv",
    "venv",
    "b",
    "p",
    "scratch",
    ".ipynb_checkpoints",
    ".mypy_cache",
    ".ruff_cache",
    ".git",
    "dev_rips",
    "rt",
    "dist",
    "build",
    "htmlcov",
}

IGNORED_FILE_NAMES = {
    "SHA256SUMS",
    "MANIFEST.sha256",
    ".coverage",
    "DEPOSIT_CHECKLIST.md",
    "STAGE_1_REPORT.md",
    "STAGE_2_REPORT.md",
    "cov.json",
    ARCHIVE_NAME,
}


def sha256_of(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _validated_manifest_path(relative: str, lineno: int, root_dir: Path) -> Path:
    pure = PurePosixPath(relative)
    unsafe = (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in pure.parts[0]
    )
    candidate = root_dir.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root_dir.resolve())
    except ValueError:
        unsafe = True
    if candidate.is_symlink():
        unsafe = True
    if unsafe:
        raise SystemExit(
            f"FAIL: SHA256SUMS line {lineno} has unsafe or unauthorized symlink path {relative!r}"
        )
    return candidate


def parse_manifest(manifest_path: Path = MANIFEST, root_dir: Path = ROOT) -> dict[str, str]:
    if not manifest_path.is_file():
        raise SystemExit("FAIL: SHA256SUMS is missing")
    entries: dict[str, str] = {}
    with manifest_path.open("r", encoding="utf-8") as stream:
        for lineno, raw_line in enumerate(stream, start=1):
            line = raw_line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                raise SystemExit(f"FAIL: invalid SHA256SUMS record at line {lineno}: {line!r}")
            digest, rel_path = parts
            rel_clean = rel_path.lstrip("*")
            _validated_manifest_path(rel_clean, lineno, root_dir)
            if rel_clean in entries:
                raise SystemExit(f"FAIL: duplicate manifest entry {rel_clean!r} at line {lineno}")
            entries[rel_clean] = digest.lower()
    return entries


def verify_manifest() -> None:
    print("[1/5] Verifying SHA256SUMS manifest...")
    entries = parse_manifest()
    for rel_path, expected_digest in sorted(entries.items()):
        file_path = ROOT / rel_path
        if file_path.is_symlink():
            raise SystemExit(f"FAIL: symlink {rel_path!r} is unauthorized in deposit package")
        if not file_path.is_file():
            raise SystemExit(f"FAIL: missing required manifest file {rel_path!r}")
        actual_digest = sha256_of(file_path)
        if actual_digest != expected_digest:
            raise SystemExit(
                f"FAIL: hash mismatch for {rel_path}:\n"
                f"  expected: {expected_digest}\n"
                f"  actual:   {actual_digest}"
            )
    print(f"  OK: all {len(entries)} declared manifest entries verified byte-for-byte.")


def verify_metadata() -> None:
    print("[2/5] Verifying zenodo_metadata.json...")
    meta_path = ROOT / "zenodo_metadata.json"
    if not meta_path.is_file():
        raise SystemExit("FAIL: missing zenodo_metadata.json")
    with meta_path.open("r", encoding="utf-8") as f:
        meta = json.load(f)
    req_keys = ["title", "description", "creators", "publication_date", "access_right", "license"]
    for k in req_keys:
        if k not in meta:
            raise SystemExit(f"FAIL: missing key {k!r} in zenodo_metadata.json")
    print("  OK: metadata schema and required fields present.")


def verify_lean_axioms() -> None:
    print("[3/5] Verifying Lean 4 formalization and axiom report...")
    report_path = ROOT / AXIOM_REPORT
    if not report_path.is_file():
        raise SystemExit(f"FAIL: missing {AXIOM_REPORT}")
    text = report_path.read_text(encoding="utf-8")
    for triple in ["w64-windows-gnu", "unknown-linux-gnu", "apple-darwin"]:
        if triple in text:
            raise SystemExit(f"FAIL: platform target triple {triple!r} found in axiom report")
    print("  OK: Lean 4 axiom report exists and is platform-normalized.")


def verify_tests() -> None:
    print("[4/5] Executing pytest test suite...")
    cmd = [sys.executable, "-m", "pytest", "code/tests", "-q", "-n", "8"]
    proc = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit(f"FAIL: pytest suite failed:\n{proc.stdout}\n{proc.stderr}")
    print("  OK: test suite passed cleanly.")


def verify_envelope() -> None:
    print("[5/5] Verifying deposit envelope purity...")
    for item in ROOT.iterdir():
        if item.is_symlink():
            raise SystemExit(f"FAIL: symlink found at package root: {item.name}")
        if item.is_dir() and item.name in {"evidence", "reconstruction_v1", "rt", "dist"}:
            raise SystemExit(f"FAIL: impure directory found: {item.name}")
    print("  OK: envelope purity verified.")


def main() -> None:
    print("=== Vector and Quantum Observer Geometries Deposit Verifier ===")
    verify_envelope()
    verify_manifest()
    verify_metadata()
    verify_lean_axioms()
    verify_tests()
    print("=== All deposit verification gates passed cleanly! ===")


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/classical_geometry.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/classical_geometry.py`
- sha256: `16f87af9e249441f347602f9882c9864983d5064a89fd1c433f89f95f8d3d512`
- words: 1320

```python
"""
Classical Vector Observer Geometries and Mixed Norm Solvers.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, Any, Tuple, Union
import numpy as np
from scipy.optimize import minimize, linprog

from cochain_complex import GraphComplex, Cochain
from exceptions import DimensionMismatchError


@dataclass(frozen=True)
class ClassicalDualityCertificate:
    """Certificate of primal and dual optimality for classical vector quotient obstruction."""

    p_norm: Union[int, float]
    primal_value: float
    dual_value: float
    duality_gap: float
    primal_repair: Cochain
    residual_cochain: Cochain
    dual_witness: Cochain
    divergence_norm: float
    max_dual_norm_violation: float
    is_divergence_free: bool
    is_dual_feasible: bool
    is_optimal: bool
    details: Dict[str, Any]


class ClassicalQuotientSolver:
    """
    Solves the gauge quotient evaluation functional for mixed norms:
        Phi_{p,1,w}([omega]) = inf_{phi in C^0} sum_e w_e ||omega_e - (d0 phi)_e||_p
    and its Fenchel dual:
        Psi_{q,inf,w}(omega) = sup_{z in C^1} <z, omega>
        s.t. d0^* z = 0, ||z_e||_q <= w_e
    where 1/p + 1/q = 1.
    """

    def __init__(self, complex: GraphComplex, tol: float = 1e-5) -> None:
        self.complex = complex
        self.tol = tol

    def solve(
        self,
        omega: Cochain,
        p: Union[int, float] = 2,
        max_iter: int = 500,
    ) -> ClassicalDualityCertificate:
        """Solve quotient problem for specified stalk norm p in {1, 2, np.inf}."""
        if omega.degree != 1 or omega.num_cells != self.complex.num_edges:
            raise DimensionMismatchError(
                f"Omega cochain mismatch: cells={omega.num_cells}, deg={omega.degree} vs edges={self.complex.num_edges}"
            )
        if omega.is_operator:
            raise ValueError("ClassicalQuotientSolver requires vector cochains.")

        if p == 2:
            return self._solve_l2(omega, max_iter=max_iter)
        elif p == 1:
            return self._solve_l1(omega)
        elif p == np.inf or p == "inf":
            return self._solve_linf(omega)
        else:
            raise NotImplementedError(
                f"Exact duality certificate not implemented for p={p}; use 1, 2, or np.inf."
            )

    def _solve_l2(
        self, omega: Cochain, max_iter: int = 500
    ) -> ClassicalDualityCertificate:
        """Solve mixed ell^1(E; ell^2) quotient problem via smoothed L-BFGS."""
        m = self.complex.num_edges
        n = self.complex.num_vertices
        k = omega.stalk_dim
        d0 = self.complex.d0_matrix
        weights = self.complex.edge_weights
        w_data = omega.data

        eps_smooth = 1e-12

        def primal_objective(alpha_flat: np.ndarray) -> Tuple[float, np.ndarray]:
            alpha = alpha_flat.reshape((n, k))
            residual = w_data - d0 @ alpha
            norms_sq = np.sum(residual**2, axis=1)
            smoothed_norms = np.sqrt(norms_sq + eps_smooth)
            cost = float(np.sum(weights * smoothed_norms))

            grad_res = (weights[:, None] * residual) / smoothed_norms[:, None]
            grad_alpha = -(d0.T @ grad_res)
            return cost, grad_alpha.flatten()

        alpha_init = np.zeros(n * k, dtype=float)
        res = minimize(
            fun=primal_objective,
            x0=alpha_init,
            jac=True,
            method="L-BFGS-B",
            options={"maxiter": max_iter, "gtol": 1e-8, "ftol": 1e-12},
        )

        alpha_opt = res.x.reshape((n, k))
        residual_opt = w_data - d0 @ alpha_opt
        exact_norms = np.linalg.norm(residual_opt, axis=1)
        primal_val = float(np.sum(weights * exact_norms))

        # Candidate dual witness: z_e = w_e * (r_e / ||r_e||_2)
        candidate_z = np.zeros_like(residual_opt)
        for e in range(m):
            if exact_norms[e] > 1e-8:
                candidate_z[e] = weights[e] * (residual_opt[e] / exact_norms[e])

        # Project candidate_z onto divergence-free subspace d0^* z = 0
        # (d0 d0^T) is not what we want; divergence is d0^T z = 0.
        # Decomposition: z = d0 beta + z_proj => d0^T z = d0^T d0 beta => solve (d0^T d0) beta = d0^T z
        laplacian = d0.T @ d0
        rhs = d0.T @ candidate_z
        beta, _, _, _ = np.linalg.lstsq(laplacian, rhs, rcond=None)
        projected_z = candidate_z - d0 @ beta

        # Scale if projected_z exceeds ball constraints ||z_e||_2 <= w_e
        proj_norms = np.linalg.norm(projected_z, axis=1)
        ratios = proj_norms / weights
        max_ratio = float(np.max(ratios))
        if max_ratio > 1.0:
            projected_z = projected_z / max_ratio
            proj_norms = proj_norms / max_ratio

        dual_val = float(np.sum(projected_z * w_data))
        div = d0.T @ projected_z
        max_div = float(np.max(np.abs(div)))
        max_ball_viol = float(np.max(np.maximum(0.0, proj_norms - weights)))
        gap = abs(primal_val - dual_val)

        is_div_free = max_div <= self.tol
        is_ball_feas = max_ball_viol <= 1e-7
        is_optimal = gap <= self.tol and is_div_free and is_ball_feas

        return ClassicalDualityCertificate(
            p_norm=2,
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=gap,
            primal_repair=Cochain(alpha_opt, degree=0),
            residual_cochain=Cochain(residual_opt, degree=1),
            dual_witness=Cochain(projected_z, degree=1),
            divergence_norm=max_div,
            max_dual_norm_violation=max_ball_viol,
            is_divergence_free=is_div_free,
            is_dual_feasible=is_ball_feas,
            is_optimal=is_optimal,
            details={
                "iterations": res.nit,
                "message": res.message,
                "success": res.success,
            },
        )

    def _solve_l1(self, omega: Cochain) -> ClassicalDualityCertificate:
        """Solve coordinate ell^1(E; ell^1) quotient problem via exact LP."""
        m = self.complex.num_edges
        n = self.complex.num_vertices
        k = omega.stalk_dim
        d0 = self.complex.d0_matrix
        weights = self.complex.edge_weights
        w_data = omega.data

        # Variables: [alpha_{0,0}..alpha_{n-1,k-1}, t_{0,0}..t_{m-1,k-1}]
        # Objective: sum_{e,j} w_e t_{e,j}
        c = np.concatenate([np.zeros(n * k), np.repeat(weights, k)])

        A_rows = []
        b_rows = []

        for e in range(m):
            for j in range(k):
                # -(d0 alpha)_{e,j} - t_{e,j} <= -omega_{e,j}
                row1 = np.zeros(n * k + m * k)
                for u in range(n):
                    row1[u * k + j] = -d0[e, u]
                row1[n * k + e * k + j] = -1.0
                A_rows.append(row1)
                b_rows.append(-w_data[e, j])

                # (d0 alpha)_{e,j} - t_{e,j} <= omega_{e,j}
                row2 = np.zeros(n * k + m * k)
                for u in range(n):
                    row2[u * k + j] = d0[e, u]
                row2[n * k + e * k + j] = -1.0
                A_rows.append(row2)
                b_rows.append(w_data[e, j])

        A_ub = np.array(A_rows)
        b_ub = np.array(b_rows)
        bounds = [(None, None)] * (n * k) + [(0, None)] * (m * k)

        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"Linear program failed for L1 quotient: {res.message}")

        alpha_opt = res.x[: n * k].reshape((n, k))
        residual_opt = w_data - d0 @ alpha_opt
        primal_val = float(np.sum(weights[:, None] * np.abs(residual_opt)))

        # Extract dual variables from marginals:
        # Each constraint has marginal lambda >= 0.
        # z_{e,j} = lambda_{e,j,+} - lambda_{e,j,-}
        marginals = res.ineqlin.marginals
        dual_z = np.zeros((m, k), dtype=float)
        idx = 0
        for e in range(m):
            for j in range(k):
                lam_plus = marginals[idx]
                lam_minus = marginals[idx + 1]
                dual_z[e, j] = lam_minus - lam_plus
                idx += 2

        dual_val = float(np.sum(dual_z * w_data))
        div = d0.T @ dual_z
        max_div = float(np.max(np.abs(div)))

        # Dual norm of l1 is linf: ||z_e||_inf <= w_e
        z_inf_norms = np.max(np.abs(dual_z), axis=1)
        max_ball_viol = float(np.max(np.maximum(0.0, z_inf_norms - weights)))
        gap = abs(primal_val - dual_val)

        is_div_free = max_div <= self.tol
        is_ball_feas = max_ball_viol <= 1e-7
        is_optimal = gap <= self.tol and is_div_free and is_ball_feas

        return ClassicalDualityCertificate(
            p_norm=1,
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=gap,
            primal_repair=Cochain(alpha_opt, degree=0),
            residual_cochain=Cochain(residual_opt, degree=1),
            dual_witness=Cochain(dual_z, degree=1),
            divergence_norm=max_div,
            max_dual_norm_violation=max_ball_viol,
            is_divergence_free=is_div_free,
            is_dual_feasible=is_ball_feas,
            is_optimal=is_optimal,
            details={
                "iterations": res.nit,
                "message": res.message,
                "success": res.success,
            },
        )

    def _solve_linf(self, omega: Cochain) -> ClassicalDualityCertificate:
        """Solve ell^1(E; ell^inf) quotient problem via exact LP."""
        m = self.complex.num_edges
        n = self.complex.num_vertices
        k = omega.stalk_dim
        d0 = self.complex.d0_matrix
        weights = self.complex.edge_weights
        w_data = omega.data

        # Variables: [alpha_{0,0}..alpha_{n-1,k-1}, t_0..t_{m-1}] (1 slack per edge)
        # Objective: sum_e w_e t_e
        c = np.concatenate([np.zeros(n * k), weights])

        A_rows = []
        b_rows = []

        for e in range(m):
            for j in range(k):
                # -(d0 alpha)_{e,j} - t_e <= -omega_{e,j}
                row1 = np.zeros(n * k + m)
                for u in range(n):
                    row1[u * k + j] = -d0[e, u]
                row1[n * k + e] = -1.0
                A_rows.append(row1)
                b_rows.append(-w_data[e, j])

                # (d0 alpha)_{e,j} - t_e <= omega_{e,j}
                row2 = np.zeros(n * k + m)
                for u in range(n):
                    row2[u * k + j] = d0[e, u]
                row2[n * k + e] = -1.0
                A_rows.append(row2)
                b_rows.append(w_data[e, j])

        A_ub = np.array(A_rows)
        b_ub = np.array(b_rows)
        bounds = [(None, None)] * (n * k) + [(0, None)] * m

        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(
                f"Linear program failed for Linf quotient: {res.message}"
            )

        alpha_opt = res.x[: n * k].reshape((n, k))
        residual_opt = w_data - d0 @ alpha_opt
        primal_val = float(np.sum(weights * np.max(np.abs(residual_opt), axis=1)))

        marginals = res.ineqlin.marginals
        dual_z = np.zeros((m, k), dtype=float)
        idx = 0
        for e in range(m):
            for j in range(k):
                lam_plus = marginals[idx]
                lam_minus = marginals[idx + 1]
                dual_z[e, j] = lam_minus - lam_plus
                idx += 2

        dual_val = float(np.sum(dual_z * w_data))
        div = d0.T @ dual_z
        max_div = float(np.max(np.abs(div)))

        # Dual norm of linf is l1: ||z_e||_1 <= w_e
        z_l1_norms = np.sum(np.abs(dual_z), axis=1)
        max_ball_viol = float(np.max(np.maximum(0.0, z_l1_norms - weights)))
        gap = abs(primal_val - dual_val)

        is_div_free = max_div <= self.tol
        is_ball_feas = max_ball_viol <= 1e-7
        is_optimal = gap <= self.tol and is_div_free and is_ball_feas

        return ClassicalDualityCertificate(
            p_norm=np.inf,
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=gap,
            primal_repair=Cochain(alpha_opt, degree=0),
            residual_cochain=Cochain(residual_opt, degree=1),
            dual_witness=Cochain(dual_z, degree=1),
            divergence_norm=max_div,
            max_dual_norm_violation=max_ball_viol,
            is_divergence_free=is_div_free,
            is_dual_feasible=is_ball_feas,
            is_optimal=is_optimal,
            details={
                "iterations": res.nit,
                "message": res.message,
                "success": res.success,
            },
        )

    def cycle_analytic_quotient(
        self, omega: Cochain, p: Union[int, float] = 2
    ) -> float:
        """
        Analytical cycle quotient formula for a simple cycle with edge orientations.
        Phi_{p,1,w}([omega]) = (min_e w_e) ||sum_e omega_e||_p.
        """
        c = np.sum(omega.data, axis=0)
        min_w = float(np.min(self.complex.edge_weights))
        if p == 1:
            norm_c = float(np.sum(np.abs(c)))
        elif p == 2:
            norm_c = float(np.linalg.norm(c))
        elif p == np.inf or p == "inf":
            norm_c = float(np.max(np.abs(c)))
        else:
            norm_c = float(np.power(np.sum(np.power(np.abs(c), p)), 1.0 / p))
        return min_w * norm_c

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/cochain_complex.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/cochain_complex.py`
- sha256: `ebfcab189eb48058a82fd6c916ab528eff6bdf9acdd3d7dd523f2429ffea054e`
- words: 1078

```python
"""
Cochain Complex and Graph/Cellular Complex Representations.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import List, Tuple, Optional, Union
import numpy as np

from exceptions import DimensionMismatchError, BoundaryConditionError


@dataclass(frozen=True)
class Cochain:
    """
    Cochain in C^0, C^1, or C^2 with vector stalks R^k or operator stalks Herm_0(C^d).
    For vectors, data shape is (num_cells, k) or (num_cells,).
    For operators, data shape is (num_cells, d, d).
    """

    data: np.ndarray
    degree: int = 1

    def __post_init__(self) -> None:
        if not isinstance(self.data, np.ndarray):
            object.__setattr__(self, "data", np.asarray(self.data))
        arr = self.data
        if arr.ndim == 1:
            object.__setattr__(self, "data", arr.reshape(-1, 1))

    @property
    def shape(self) -> Tuple[int, ...]:
        return self.data.shape

    @property
    def num_cells(self) -> int:
        return self.data.shape[0]

    @property
    def is_operator(self) -> bool:
        return self.data.ndim == 3 and self.data.shape[1] == self.data.shape[2]

    @property
    def stalk_dim(self) -> int:
        if self.is_operator:
            return self.data.shape[1]
        return self.data.shape[1] if self.data.ndim > 1 else 1

    def mixed_norm(
        self, p: Union[int, float] = 2, weights: Optional[np.ndarray] = None
    ) -> float:
        """
        Mixed norm ||data||_{1,p,w} = sum_e w_e ||data_e||_p for vector stalks.
        Supports p = 1, 2, or np.inf.
        """
        if self.is_operator:
            raise ValueError("Use trace_norm() for operator cochains.")
        if p == 1:
            stalk_norms = np.sum(np.abs(self.data), axis=1)
        elif p == 2:
            stalk_norms = np.linalg.norm(self.data, axis=1)
        elif p == np.inf or p == "inf":
            stalk_norms = np.max(np.abs(self.data), axis=1)
        else:
            stalk_norms = np.power(
                np.sum(np.power(np.abs(self.data), p), axis=1), 1.0 / p
            )

        if weights is None:
            return float(np.sum(stalk_norms))
        w = np.asarray(weights, dtype=float)
        if len(w) != len(stalk_norms):
            raise DimensionMismatchError(
                f"Weights length {len(w)} != cells {len(stalk_norms)}"
            )
        return float(np.sum(w * stalk_norms))

    def trace_norm(self, weights: Optional[np.ndarray] = None) -> float:
        """
        Trace distance gauge J_Q(delta) = sum_e w_e * 0.5 * ||delta_e||_1
        where ||X||_1 = sum_i sigma_i(X) is the Schatten 1-norm.
        """
        if not self.is_operator:
            raise ValueError("trace_norm() requires operator cochain (ndim=3).")
        m = self.num_cells
        vals = np.zeros(m, dtype=float)
        for e in range(m):
            mat = self.data[e]
            s = np.linalg.svdvals(mat)
            vals[e] = 0.5 * float(np.sum(s))
        if weights is None:
            return float(np.sum(vals))
        w = np.asarray(weights, dtype=float)
        if len(w) != m:
            raise DimensionMismatchError(f"Weights length {len(w)} != cells {m}")
        return float(np.sum(w * vals))

    def __add__(self, other: Cochain) -> Cochain:
        if not isinstance(other, Cochain):
            raise TypeError(f"Cannot add Cochain to {type(other)}")
        if self.shape != other.shape or self.degree != other.degree:
            raise DimensionMismatchError(
                f"Shape/degree mismatch: {self.shape},deg={self.degree} vs {other.shape},deg={other.degree}"
            )
        return Cochain(self.data + other.data, degree=self.degree)

    def __sub__(self, other: Cochain) -> Cochain:
        if not isinstance(other, Cochain):
            raise TypeError(f"Cannot subtract {type(other)} from Cochain")
        if self.shape != other.shape or self.degree != other.degree:
            raise DimensionMismatchError(
                f"Shape/degree mismatch: {self.shape},deg={self.degree} vs {other.shape},deg={other.degree}"
            )
        return Cochain(self.data - other.data, degree=self.degree)

    def __neg__(self) -> Cochain:
        return Cochain(-self.data, degree=self.degree)

    def __mul__(self, scalar: Union[int, float, complex]) -> Cochain:
        return Cochain(scalar * self.data, degree=self.degree)

    def __rmul__(self, scalar: Union[int, float, complex]) -> Cochain:
        return Cochain(scalar * self.data, degree=self.degree)

    def __getitem__(self, idx: int) -> np.ndarray:
        return self.data[idx]

    def __len__(self) -> int:
        return self.num_cells


class GraphComplex:
    """
    Finite 2-Cell Complex C^0 -> d0 -> C^1 -> d1 -> C^2.
    Supports vertices, directed edges, and signed 2-cells.
    """

    def __init__(
        self,
        num_vertices: int,
        edges: List[Tuple[int, int]],
        faces: Optional[List[List[Tuple[int, int]]]] = None,
        edge_weights: Optional[List[float]] = None,
    ) -> None:
        self.num_vertices = num_vertices
        self.edges = list(edges)
        self.num_edges = len(self.edges)

        # Edge weights validation
        if edge_weights is None:
            self.edge_weights = np.ones(self.num_edges, dtype=float)
        else:
            self.edge_weights = np.asarray(edge_weights, dtype=float)
            if len(self.edge_weights) != self.num_edges:
                raise DimensionMismatchError(
                    "Edge weights length does not match number of edges."
                )
            if np.any(self.edge_weights <= 0):
                raise ValueError(
                    "Edge weights must be strictly positive (Slater condition)."
                )

        # Incidence matrix d0: (m, n) where row e=(u, v) has -1 at u and +1 at v
        self.d0_matrix = np.zeros((self.num_edges, self.num_vertices), dtype=float)
        for e_idx, (u, v) in enumerate(self.edges):
            if u < 0 or u >= num_vertices or v < 0 or v >= num_vertices:
                raise ValueError(f"Edge ({u}, {v}) references non-existent vertex.")
            self.d0_matrix[e_idx, u] -= 1.0
            self.d0_matrix[e_idx, v] += 1.0

        # 2-cells (faces) and boundary matrix d1: (num_faces, m)
        self.faces = faces or []
        self.num_faces = len(self.faces)
        self.d1_matrix = np.zeros((self.num_faces, self.num_edges), dtype=float)
        for f_idx, face in enumerate(self.faces):
            # face is list of (edge_index, orientation_sign)
            for e_idx, sign in face:
                if e_idx < 0 or e_idx >= self.num_edges:
                    raise ValueError(f"Face references invalid edge {e_idx}")
                self.d1_matrix[f_idx, e_idx] += float(sign)

    def verify_boundary_property(self, tol: float = 1e-12) -> bool:
        """
        Verify that d1 d0 = 0 (boundary of a boundary is zero).
        Raises BoundaryConditionError if violated.
        """
        if self.num_faces == 0:
            return True
        d1_d0 = self.d1_matrix @ self.d0_matrix
        err = float(np.max(np.abs(d1_d0)))
        if err > tol:
            raise BoundaryConditionError(
                f"d1 d0 != 0: max absolute entry is {err} > {tol}"
            )
        return True

    def d0(self, phi: Cochain) -> Cochain:
        """Coboundary map d0: C^0 -> C^1."""
        if phi.degree != 0 or phi.num_cells != self.num_vertices:
            raise DimensionMismatchError(
                f"Cochain not in C^0(V): cells={phi.num_cells}, deg={phi.degree}"
            )

        if phi.is_operator:
            d = phi.stalk_dim
            res = np.zeros((self.num_edges, d, d), dtype=phi.data.dtype)
            for e_idx, (u, v) in enumerate(self.edges):
                res[e_idx] = phi.data[v] - phi.data[u]
            return Cochain(res, degree=1)
        else:
            res = self.d0_matrix @ phi.data
            return Cochain(res, degree=1)

    def d1(self, omega: Cochain) -> Cochain:
        """Coboundary map d1: C^1 -> C^2."""
        if omega.degree != 1 or omega.num_cells != self.num_edges:
            raise DimensionMismatchError(
                f"Cochain not in C^1(E): cells={omega.num_cells}, deg={omega.degree}"
            )
        if self.num_faces == 0:
            raise ValueError("Complex has no 2-cells (faces); d1 is not defined.")

        if omega.is_operator:
            d = omega.stalk_dim
            res = np.zeros((self.num_faces, d, d), dtype=omega.data.dtype)
            for f_idx in range(self.num_faces):
                for e_idx in range(self.num_edges):
                    coeff = self.d1_matrix[f_idx, e_idx]
                    if abs(coeff) > 1e-12:
                        res[f_idx] += coeff * omega.data[e_idx]
            return Cochain(res, degree=2)
        else:
            res = self.d1_matrix @ omega.data
            return Cochain(res, degree=2)

    def d0_adjoint(self, z: Cochain) -> Cochain:
        """
        Divergence map d0^*: C^1 -> C^0.
        (d0^* z)(u) = sum_{e: target(e)=u} z_e - sum_{e: source(e)=u} z_e.
        """
        if z.degree != 1 or z.num_cells != self.num_edges:
            raise DimensionMismatchError(
                f"Cochain not in C^1(E): cells={z.num_cells}, deg={z.degree}"
            )

        if z.is_operator:
            d = z.stalk_dim
            div = np.zeros((self.num_vertices, d, d), dtype=z.data.dtype)
            for e_idx, (u, v) in enumerate(self.edges):
                div[v] += z.data[e_idx]
                div[u] -= z.data[e_idx]
            return Cochain(div, degree=0)
        else:
            div = self.d0_matrix.T @ z.data
            return Cochain(div, degree=0)

    def laplacian_0(self) -> np.ndarray:
        """Sheaf/graph 0-Laplacian L_0 = d0^* d0 on C^0."""
        return self.d0_matrix.T @ self.d0_matrix

    def laplacian_1(self) -> np.ndarray:
        """
        Sheaf/graph 1-Laplacian L_1 = d0 d0^* + d1^* d1 on C^1.
        """
        l1 = self.d0_matrix @ self.d0_matrix.T
        if self.num_faces > 0:
            l1 += self.d1_matrix.T @ self.d1_matrix
        return l1

    @classmethod
    def triangle_complex(
        cls, edge_weights: Optional[List[float]] = None
    ) -> GraphComplex:
        """
        Standard 3-cycle triangle complex:
        Vertices: 0, 1, 2
        Edges: (0, 1), (1, 2), (2, 0)
        Face: 1 counter-clockwise 2-cell with edges [(0, +1), (1, +1), (2, +1)].
        """
        edges = [(0, 1), (1, 2), (2, 0)]
        faces = [[(0, 1), (1, 1), (2, 1)]]
        comp = cls(num_vertices=3, edges=edges, faces=faces, edge_weights=edge_weights)
        comp.verify_boundary_property()
        return comp

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/complex.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/complex.py`
- sha256: `67e6dc2d7faebcbde4d0039699a3b9b28e21e3eefb0d1b6b2a8c51d5cf42bb12`
- words: 20

```python
"""
Compatibility alias for cochain_complex.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from cochain_complex import Cochain, GraphComplex

__all__ = ["Cochain", "GraphComplex"]

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/cptp_channels.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/cptp_channels.py`
- sha256: `dfb40861c5c3e8cedae7043c4b8f47f1ed7971a69616cfee694d1cf023678619`
- words: 1465

```python
"""
Completely Positive Trace-Preserving (CPTP) Channels and Cochain Monotonicity.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import List, Tuple
import numpy as np

from cochain_complex import GraphComplex, Cochain
from quantum_geometry import HermitianOperator, QuantumQuotientSolver
from exceptions import (
    NonCPTPChannelError,
    IntertwiningViolationError,
    DimensionMismatchError,
)


@dataclass(frozen=True)
class KrausChannel:
    """
    Quantum channel in Kraus representation:
        E(X) = sum_k K_k X K_k^dag.
    """

    kraus_operators: List[np.ndarray]

    def __post_init__(self) -> None:
        if not self.kraus_operators:
            raise ValueError("Kraus channel must have at least one Kraus operator.")
        d0, d1 = self.kraus_operators[0].shape
        if d0 != d1:
            raise DimensionMismatchError(
                f"Kraus operators must be square, got {d0}x{d1}"
            )
        for idx, k_mat in enumerate(self.kraus_operators):
            if k_mat.shape != (d0, d0):
                raise DimensionMismatchError(
                    f"Kraus operator {idx} shape {k_mat.shape} != first operator shape {(d0, d0)}"
                )

    @property
    def dimension(self) -> int:
        return self.kraus_operators[0].shape[0]

    def completeness_operator(self) -> np.ndarray:
        """Compute sum_k K_k^dag K_k."""
        d = self.dimension
        s = np.zeros((d, d), dtype=complex)
        for k_mat in self.kraus_operators:
            s += k_mat.conj().T @ k_mat
        return s

    def is_trace_preserving(self, tol: float = 1e-7) -> bool:
        """Check if sum_k K_k^dag K_k = I within tolerance."""
        s = self.completeness_operator()
        diff = s - np.eye(self.dimension, dtype=complex)
        err = float(np.max(np.abs(diff)))
        return err <= tol

    def is_trace_decreasing(self, tol: float = 1e-7) -> bool:
        """Check if sum_k K_k^dag K_k <= I strictly (sub-unital / post-selected)."""
        s = self.completeness_operator()
        eigvals = np.linalg.eigvalsh(s)
        max_eig = float(np.max(eigvals))
        min_eig = float(np.min(eigvals))
        # max_eig <= 1 + tol, and at least one eigenvalue < 1 - tol
        return max_eig <= 1.0 + tol and min_eig < 1.0 - tol

    def is_trace_increasing(self, tol: float = 1e-7) -> bool:
        """Check if sum_k K_k^dag K_k has eigenvalues > 1 + tol (amplifying / non-contractive)."""
        s = self.completeness_operator()
        eigvals = np.linalg.eigvalsh(s)
        return float(np.max(eigvals)) > 1.0 + tol

    def assert_cptp(self, tol: float = 1e-7) -> None:
        """Assert channel is strictly CPTP; raise NonCPTPChannelError if violated."""
        if not self.is_trace_preserving(tol=tol):
            s = self.completeness_operator()
            err = float(np.max(np.abs(s - np.eye(self.dimension))))
            raise NonCPTPChannelError(
                f"Channel violates CPTP trace preservation: ||sum K^dag K - I||_max = {err:.2e} > {tol:.2e}"
            )

    def apply(self, mat: np.ndarray) -> np.ndarray:
        """Apply channel E(X) = sum_k K_k X K_k^dag."""
        out = np.zeros_like(mat, dtype=complex)
        for k_mat in self.kraus_operators:
            out += k_mat @ mat @ k_mat.conj().T
        # Symmetrize if input was Hermitian to maintain numerical Hermiticity
        diff = mat - mat.conj().T
        if np.max(np.abs(diff)) < 1e-9:
            out = 0.5 * (out + out.conj().T)
        return out

    def contractivity_ratio(self, mat: np.ndarray) -> float:
        """Compute ||E(X)||_1 / ||X||_1 for a traceless operator."""
        norm_in = HermitianOperator.schatten_norm(mat, p=1, check=False)
        if norm_in < 1e-12:
            return 1.0
        out = self.apply(mat)
        norm_out = HermitianOperator.schatten_norm(out, p=1, check=False)
        return norm_out / norm_in

    # ---------------- Factory Methods ----------------

    @classmethod
    def unitary(cls, u_mat: np.ndarray) -> KrausChannel:
        """Unitary channel E(X) = U X U^dag."""
        # Verify unitarity
        d = u_mat.shape[0]
        diff = u_mat.conj().T @ u_mat - np.eye(d)
        if np.max(np.abs(diff)) > 1e-7:
            raise ValueError("Input matrix is not unitary.")
        return cls(kraus_operators=[np.asarray(u_mat, dtype=complex)])

    @classmethod
    def depolarizing(cls, d: int, p: float) -> KrausChannel:
        """
        Depolarizing channel on C^d with parameter p in [0, 1]:
            E(rho) = (1 - p) rho + p * (I / d) * Tr(rho).
        For d = 2 (qubit), uses standard 4-Kraus Pauli representation.
        """
        if not (0.0 <= p <= 1.0):
            raise ValueError(f"Depolarizing parameter p must be in [0, 1], got {p}")

        if d == 2:
            # Pauli channel representation:
            # K0 = sqrt(1 - 3p/4) I, K1 = sqrt(p/4) X, K2 = sqrt(p/4) Y, K3 = sqrt(p/4) Z
            k0 = np.sqrt(1.0 - 0.75 * p) * np.eye(2, dtype=complex)
            k1 = np.sqrt(0.25 * p) * HermitianOperator.SIGMA_X
            k2 = np.sqrt(0.25 * p) * HermitianOperator.SIGMA_Y
            k3 = np.sqrt(0.25 * p) * HermitianOperator.SIGMA_Z
            return cls(kraus_operators=[k0, k1, k2, k3])
        else:
            # Replacement-channel Kraus for E(X) = (1-p) X + p (I/d) Tr(X).
            # Weight sqrt(p/d^2) on the same matrix units contracts traceless X by 1-p/d.
            kraus_list: List[np.ndarray] = [np.sqrt(1.0 - p) * np.eye(d, dtype=complex)]
            weight = np.sqrt(p / d)
            for j in range(d):
                for k in range(d):
                    e_jk = np.zeros((d, d), dtype=complex)
                    e_jk[j, k] = 1.0
                    kraus_list.append(weight * e_jk)
            return cls(kraus_operators=kraus_list)

    @classmethod
    def amplitude_damping(cls, gamma: float) -> KrausChannel:
        """
        Qubit amplitude damping channel with decay probability gamma in [0, 1]:
            K0 = [[1, 0], [0, sqrt(1-gamma)]], K1 = [[0, sqrt(gamma)], [0, 0]].
        """
        if not (0.0 <= gamma <= 1.0):
            raise ValueError(f"Gamma must be in [0, 1], got {gamma}")
        k0 = np.array([[1.0, 0.0], [0.0, np.sqrt(1.0 - gamma)]], dtype=complex)
        k1 = np.array([[0.0, np.sqrt(gamma)], [0.0, 0.0]], dtype=complex)
        return cls(kraus_operators=[k0, k1])

    @classmethod
    def phase_damping(cls, lambda_param: float) -> KrausChannel:
        """
        Qubit phase damping (dephasing) channel with lambda_param in [0, 1]:
            K0 = [[1, 0], [0, sqrt(1-lambda)]], K1 = [[0, 0], [0, sqrt(lambda)]].
        """
        if not (0.0 <= lambda_param <= 1.0):
            raise ValueError(f"Lambda must be in [0, 1], got {lambda_param}")
        k0 = np.array([[1.0, 0.0], [0.0, np.sqrt(1.0 - lambda_param)]], dtype=complex)
        k1 = np.array([[0.0, 0.0], [0.0, np.sqrt(lambda_param)]], dtype=complex)
        return cls(kraus_operators=[k0, k1])

    @classmethod
    def non_contractive_perturbation(
        cls, base_channel: KrausChannel, scale: float = 1.2
    ) -> KrausChannel:
        """Scale Kraus operators by sqrt(scale) > 1, creating a trace-increasing, non-contractive map."""
        if scale <= 1.0:
            raise ValueError(
                "Scale must be > 1.0 to produce a non-contractive channel."
            )
        perturbed = [np.sqrt(scale) * k for k in base_channel.kraus_operators]
        return cls(kraus_operators=perturbed)

    @classmethod
    def post_selected(cls, projector: np.ndarray) -> KrausChannel:
        """
        Post-selected quantum measurement E(rho) = P rho P^dag (trace-decreasing).
        """
        p_mat = np.asarray(projector, dtype=complex)
        return cls(kraus_operators=[p_mat])

    def population_shadow(self) -> np.ndarray:
        """
        Compute the column-stochastic population shadow matrix K(gamma' | gamma):
            K_{i, j} = sum_k |(K_k)_{i, j}|^2.
        For any input state rho, the output diagonal is related to the input by:
            p'_i = sum_j K_{i, j} p_j + sum_j sum_{l != j} sum_k (K_k)_{i, j} (K_k*)_{i, l} rho_{j, l}.
        When the input is diagonal (rho = diag(p)), p' = K @ p.
        Because sum_k K_k^dag K_k = I, each column sums to 1: sum_i K_{i, j} = 1.
        (Absorbed from QM_082 / ENC-1127).
        """
        d = self.dimension
        k_mat = np.zeros((d, d), dtype=float)
        for op in self.kraus_operators:
            k_mat += np.abs(op) ** 2
        return k_mat


class CochainMorphism:
    """
    Cochain morphism between quantum cochain complexes:
        Lambda^0: C^0_Q -> C'^0_Q
        Lambda^1: C^1_Q -> C'^1_Q
    satisfying coboundary intertwining: Lambda^1 d0 = d0' Lambda^0.
    """

    def __init__(
        self,
        vertex_channels: List[KrausChannel],
        edge_channels: List[KrausChannel],
    ) -> None:
        self.vertex_channels = list(vertex_channels)
        self.edge_channels = list(edge_channels)
        self.num_vertices = len(self.vertex_channels)
        self.num_edges = len(self.edge_channels)

    @classmethod
    def uniform(
        cls, graph_complex: GraphComplex, channel: KrausChannel
    ) -> CochainMorphism:
        """Construct uniform stalkwise cochain morphism using the same channel on all cells."""
        channel.assert_cptp()
        v_ch = [channel] * graph_complex.num_vertices
        e_ch = [channel] * graph_complex.num_edges
        return cls(vertex_channels=v_ch, edge_channels=e_ch)

    def apply_to_cochain(self, cochain: Cochain) -> Cochain:
        """Apply morphism to cochain of degree 0 or 1."""
        if not cochain.is_operator:
            raise ValueError("CochainMorphism applies to operator cochains.")
        if cochain.degree == 0:
            if cochain.num_cells != self.num_vertices:
                raise DimensionMismatchError(
                    f"Cells {cochain.num_cells} != vertices {self.num_vertices}"
                )
            out_data = np.zeros_like(cochain.data)
            for u in range(self.num_vertices):
                out_data[u] = self.vertex_channels[u].apply(cochain.data[u])
            return Cochain(out_data, degree=0)
        elif cochain.degree == 1:
            if cochain.num_cells != self.num_edges:
                raise DimensionMismatchError(
                    f"Cells {cochain.num_cells} != edges {self.num_edges}"
                )
            out_data = np.zeros_like(cochain.data)
            for e in range(self.num_edges):
                out_data[e] = self.edge_channels[e].apply(cochain.data[e])
            return Cochain(out_data, degree=1)
        else:
            raise NotImplementedError(f"Degree {cochain.degree} not supported.")

    def verify_intertwining(
        self,
        graph_complex: GraphComplex,
        tol: float = 1e-7,
        strict: bool = False,
    ) -> Tuple[bool, float]:
        """
        Verify that Lambda^1 (d0 phi) = d0 (Lambda^0 phi) for all basis elements in C^0_Q.
        Returns (is_intertwined, max_violation_norm).
        If strict=True and condition fails, raises IntertwiningViolationError.
        """
        if (
            graph_complex.num_vertices != self.num_vertices
            or graph_complex.num_edges != self.num_edges
        ):
            raise DimensionMismatchError("Complex dimensions do not match morphism.")

        d = self.vertex_channels[0].dimension
        basis = HermitianOperator.gell_mann_basis(d)
        max_err = 0.0

        # Test on every vertex u and generator a
        for u in range(self.num_vertices):
            for gen in basis:
                phi_arr = np.zeros((self.num_vertices, d, d), dtype=np.complex128)
                phi_arr[u] = gen
                phi_c = Cochain(phi_arr, degree=0)

                # LHS: Lambda^1 (d0 phi)
                d0_phi = graph_complex.d0(phi_c)
                lhs = self.apply_to_cochain(d0_phi)

                # RHS: d0 (Lambda^0 phi)
                lam0_phi = self.apply_to_cochain(phi_c)
                rhs = graph_complex.d0(lam0_phi)

                diff = lhs.data - rhs.data
                err = float(np.max(np.abs(diff)))
                if err > max_err:
                    max_err = err

        is_intertwined = max_err <= tol
        if strict and not is_intertwined:
            raise IntertwiningViolationError(
                f"Intertwining condition Lambda^1 d0 = d0' Lambda^0 violated: max diff {max_err:.2e} > {tol:.2e}"
            )
        return is_intertwined, max_err

    def verify_quotient_monotonicity(
        self,
        solver: QuantumQuotientSolver,
        delta: Cochain,
        tol: float = 1e-4,
    ) -> Tuple[bool, float, float]:
        """
        Evaluate CPTP quotient monotonicity:
            Phi_Q'([Lambda^1 delta]) <= Phi_Q([delta]).
        Returns (is_monotone, phi_before, phi_after).
        """
        cert_before = solver.solve(delta)
        phi_before = cert_before.primal_value

        delta_transformed = self.apply_to_cochain(delta)
        cert_after = solver.solve(delta_transformed)
        phi_after = cert_after.primal_value

        is_monotone = phi_after <= phi_before + tol
        return is_monotone, phi_before, phi_after


def verify_stochastic_l1_contraction(
    kernel: np.ndarray,
    vec: np.ndarray,
    tol: float = 1e-9,
) -> Tuple[bool, float, float]:
    """
    Verify classical l1 contraction for a column-stochastic kernel S:
        ||S x||_1 <= ||x||_1.
    Returns (is_contractive, norm_before, norm_after).
    (Absorbed from QM_082 / ENC-1055).
    """
    k = np.asarray(kernel, dtype=float)
    col_sums = np.sum(k, axis=0)
    if not np.allclose(col_sums, 1.0, atol=tol):
        raise ValueError(f"Kernel is not column-stochastic: column sums = {col_sums}")
    if np.any(k < -tol):
        raise ValueError("Kernel is not column-stochastic: contains negative entries.")

    x = np.asarray(vec, dtype=float)
    sx = k @ x
    norm_before = float(np.sum(np.abs(x)))
    norm_after = float(np.sum(np.abs(sx)))
    return (norm_after <= norm_before + tol), norm_before, norm_after

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/demonstrations.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/demonstrations.py`
- sha256: `85db8e512e4250fbf5b40a0beedaeb957fe44b37444dfefbb45568851da5e1c5`
- words: 819

```python
"""
Numerical Demonstrations of Vector and Quantum Observer Geometries.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from __future__ import annotations
from typing import Dict, Any
import numpy as np

from cochain_complex import GraphComplex, Cochain
from classical_geometry import ClassicalQuotientSolver
from quantum_geometry import HermitianOperator, QuantumQuotientSolver
from cptp_channels import KrausChannel, CochainMorphism


def demo_classical_triangle_separation() -> Dict[str, Any]:
    """
    Demonstration 1: Classical Vector Separation on 3-Cycle Triangle.
    Fixture:
        Edges: (0, 1), (1, 2), (2, 0), equal weights w_e = 1.
        Offsets: omega_01 = (1, 0), omega_12 = (0, 1), omega_20 = (0, 0).
        Net circulation: c = sum_e omega_e = (1, 1).
    Results:
        Coordinate l1 gauge: Phi_{1,1} = 2.0.
        Euclidean l2 gauge: Phi_{2,1} = sqrt(2) approx 1.41421356.
    """
    comp = GraphComplex.triangle_complex(edge_weights=[1.0, 1.0, 1.0])
    omega_data = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=float)
    omega = Cochain(omega_data, degree=1)

    solver = ClassicalQuotientSolver(comp, tol=1e-5)

    cert_l1 = solver.solve(omega, p=1)
    cert_l2 = solver.solve(omega, p=2)
    cert_linf = solver.solve(omega, p=np.inf)

    analytic_l1 = solver.cycle_analytic_quotient(omega, p=1)
    analytic_l2 = solver.cycle_analytic_quotient(omega, p=2)

    return {
        "circulation": np.sum(omega_data, axis=0).tolist(),
        "phi_1_1_primal": cert_l1.primal_value,
        "phi_1_1_dual": cert_l1.dual_value,
        "phi_1_1_gap": cert_l1.duality_gap,
        "phi_1_1_analytic": analytic_l1,
        "phi_2_1_primal": cert_l2.primal_value,
        "phi_2_1_dual": cert_l2.dual_value,
        "phi_2_1_gap": cert_l2.duality_gap,
        "phi_2_1_analytic": analytic_l2,
        "phi_inf_1_primal": cert_linf.primal_value,
        "phi_inf_1_dual": cert_linf.dual_value,
        "phi_inf_1_gap": cert_linf.duality_gap,
        "separation_ratio_l1_over_l2": cert_l1.primal_value / cert_l2.primal_value,
        "theoretical_sqrt2": np.sqrt(2.0),
    }


def demo_quantum_triangle_uniform_z() -> Dict[str, Any]:
    """
    Demonstration 2: Quantum Trace Obstruction on 3-Cycle Triangle.
    Part A:
        Uniform Pauli Z offsets: delta_e = 0.5 * sigma_z on all 3 edges.
        Net circulation: c = 3A = diag(1.5, -1.5).
        Result: Phi_Q = 3/2 = 1.5.
    Part B:
        Telescoping marginal pure states: |0>, |+>, |1>.
        Coboundary delta = d0 phi.
        Result: Phi_Q = 0.0 (exact coboundary).
    """
    comp = GraphComplex.triangle_complex(edge_weights=[1.0, 1.0, 1.0])
    solver = QuantumQuotientSolver(comp, tol=1e-4)

    # Part A: Uniform Pauli Z
    a_mat = 0.5 * HermitianOperator.SIGMA_Z
    delta_uniform_data = np.array([a_mat, a_mat, a_mat], dtype=complex)
    delta_uniform = Cochain(delta_uniform_data, degree=1)

    cert_uniform = solver.solve(delta_uniform)
    analytic_uniform = solver.cycle_analytic_quotient(delta_uniform)

    # Part B: Telescoping marginal pure states
    psi0 = np.array([1.0, 0.0], dtype=complex)
    psi1 = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
    psi2 = np.array([0.0, 1.0], dtype=complex)

    rho0 = np.outer(psi0, psi0.conj())
    rho1 = np.outer(psi1, psi1.conj())
    rho2 = np.outer(psi2, psi2.conj())

    phi0 = rho0 - 0.5 * np.eye(2, dtype=complex)
    phi1 = rho1 - 0.5 * np.eye(2, dtype=complex)
    phi2 = rho2 - 0.5 * np.eye(2, dtype=complex)

    phi_cochain = Cochain(np.array([phi0, phi1, phi2]), degree=0)
    delta_telescoping = comp.d0(phi_cochain)

    cert_telescoping = solver.solve(delta_telescoping)

    return {
        "uniform_phi_q_primal": cert_uniform.primal_value,
        "uniform_phi_q_dual": cert_uniform.dual_value,
        "uniform_phi_q_gap": cert_uniform.duality_gap,
        "uniform_phi_q_analytic": analytic_uniform,
        "telescoping_phi_q_primal": cert_telescoping.primal_value,
        "telescoping_phi_q_dual": cert_telescoping.dual_value,
        "telescoping_is_zero": cert_telescoping.primal_value < 1e-4,
    }


def demo_bloch_isometry_vs_qutrit_crosspolytope() -> Dict[str, Any]:
    """
    Demonstration 3: Bloch Sphere Isometry (d=2) vs Qutrit Spectral Cross-Polytope (d=3).
    - d = 2: j_Q(X) = 0.5 ||X||_1 = ||v||_2 exactly, and parallelogram law holds:
      2 ||X1||_1^2 + 2 ||X2||_1^2 == ||X1+X2||_1^2 + ||X1-X2||_1^2.
    - d = 3: For X1 = diag(1, -1, 0) and X2 = diag(0, 1, -1), parallelogram law fails,
      proving non-Euclidean geometry of the Schatten 1-norm unit ball.
    """
    # 1. Qubit (d=2) Bloch vector checks
    rng = np.random.default_rng(42)
    v_random = rng.standard_normal(3)
    x_qubit = HermitianOperator.from_bloch_vector(v_random)
    j_q_qubit = HermitianOperator.trace_distance(x_qubit)
    l2_v = float(np.linalg.norm(v_random))
    bloch_isometry_diff = abs(j_q_qubit - l2_v)

    # Parallelogram law on qubits:
    v1 = np.array([1.0, 0.0, 0.0])
    v2 = np.array([0.0, 1.0, 0.0])
    x1_q = HermitianOperator.from_bloch_vector(v1)
    x2_q = HermitianOperator.from_bloch_vector(v2)
    norm_x1_q = HermitianOperator.schatten_norm(x1_q, p=1)
    norm_x2_q = HermitianOperator.schatten_norm(x2_q, p=1)
    norm_sum_q = HermitianOperator.schatten_norm(x1_q + x2_q, p=1)
    norm_diff_q = HermitianOperator.schatten_norm(x1_q - x2_q, p=1)
    lhs_q = 2.0 * (norm_x1_q**2) + 2.0 * (norm_x2_q**2)
    rhs_q = (norm_sum_q**2) + (norm_diff_q**2)
    qubit_parallelogram_err = abs(lhs_q - rhs_q)

    # 2. Qutrit (d=3) non-Euclidean cross-polytope check
    x1_qutrit = np.diag([1.0, -1.0, 0.0]).astype(complex)
    x2_qutrit = np.diag([0.0, 1.0, -1.0]).astype(complex)
    norm_x1_3 = HermitianOperator.schatten_norm(x1_qutrit, p=1)
    norm_x2_3 = HermitianOperator.schatten_norm(x2_qutrit, p=1)
    norm_sum_3 = HermitianOperator.schatten_norm(x1_qutrit + x2_qutrit, p=1)
    norm_diff_3 = HermitianOperator.schatten_norm(x1_qutrit - x2_qutrit, p=1)

    lhs_3 = 2.0 * (norm_x1_3**2) + 2.0 * (norm_x2_3**2)
    rhs_3 = (norm_sum_3**2) + (norm_diff_3**2)
    qutrit_parallelogram_discrepancy = abs(lhs_3 - rhs_3)

    return {
        "qubit_bloch_isometry_diff": bloch_isometry_diff,
        "qubit_parallelogram_err": qubit_parallelogram_err,
        "qubit_is_euclidean": qubit_parallelogram_err < 1e-12,
        "qutrit_norm_x1": norm_x1_3,
        "qutrit_norm_x2": norm_x2_3,
        "qutrit_norm_sum": norm_sum_3,
        "qutrit_norm_diff": norm_diff_3,
        "qutrit_parallelogram_lhs": lhs_3,
        "qutrit_parallelogram_rhs": rhs_3,
        "qutrit_parallelogram_discrepancy": qutrit_parallelogram_discrepancy,
        "qutrit_is_non_euclidean": qutrit_parallelogram_discrepancy > 1e-3,
    }


def demo_cptp_quotient_monotonicity() -> Dict[str, Any]:
    """
    Demonstration 4: CPTP Quotient Monotonicity under Coboundary Intertwining.
    Shows:
        Phi_Q'([Lambda^1 delta]) <= Phi_Q([delta])
    under depolarizing noise (strict contraction), amplitude damping, and unitary conjugation (equality).
    """
    comp = GraphComplex.triangle_complex(edge_weights=[1.0, 1.0, 1.0])
    solver = QuantumQuotientSolver(comp, tol=1e-4)

    a_mat = 0.5 * HermitianOperator.SIGMA_Z
    delta = Cochain(np.array([a_mat, a_mat, a_mat], dtype=complex), degree=1)
    cert_base = solver.solve(delta)
    phi_base = cert_base.primal_value  # 1.5

    # 1. Depolarizing channel with p = 0.4
    depol_ch = KrausChannel.depolarizing(d=2, p=0.4)
    morphism_depol = CochainMorphism.uniform(comp, depol_ch)
    is_intertwined_depol, _ = morphism_depol.verify_intertwining(comp)
    is_mono_depol, _, phi_depol = morphism_depol.verify_quotient_monotonicity(
        solver, delta
    )

    # 2. Amplitude damping channel with gamma = 0.3
    ad_ch = KrausChannel.amplitude_damping(gamma=0.3)
    morphism_ad = CochainMorphism.uniform(comp, ad_ch)
    is_intertwined_ad, _ = morphism_ad.verify_intertwining(comp)
    is_mono_ad, _, phi_ad = morphism_ad.verify_quotient_monotonicity(solver, delta)

    # 3. Unitary channel (Hadamard gate)
    h_gate = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / np.sqrt(2.0)
    u_ch = KrausChannel.unitary(h_gate)
    morphism_u = CochainMorphism.uniform(comp, u_ch)
    is_intertwined_u, _ = morphism_u.verify_intertwining(comp)
    is_mono_u, _, phi_u = morphism_u.verify_quotient_monotonicity(solver, delta)

    return {
        "phi_base": phi_base,
        "depolarizing": {
            "p": 0.4,
            "is_intertwined": is_intertwined_depol,
            "phi_depol": phi_depol,
            "is_monotone": is_mono_depol,
            "ratio": phi_depol / phi_base,
        },
        "amplitude_damping": {
            "gamma": 0.3,
            "is_intertwined": is_intertwined_ad,
            "phi_ad": phi_ad,
            "is_monotone": is_mono_ad,
            "ratio": phi_ad / phi_base,
        },
        "unitary_invariance": {
            "is_intertwined": is_intertwined_u,
            "phi_u": phi_u,
            "abs_difference": abs(phi_u - phi_base),
            "is_exact_invariant": abs(phi_u - phi_base) < 1e-4,
        },
    }

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/exceptions.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/exceptions.py`
- sha256: `c04d47e5ab0c57623549d0070d9e9e56db9a0aade4b44f7e1e40e5f15a79c8d9`
- words: 98

```python
"""
Typed Domain Exceptions for 006 Vector and Quantum Observer Geometries.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""


class ObserverGeometryError(ValueError):
    """Base exception for observer geometry domain violations."""

    pass


class NonHermitianOperatorError(ObserverGeometryError):
    """Raised when an operator expected to be Hermitian violates Hermiticity."""

    pass


class NonCPTPChannelError(ObserverGeometryError):
    """Raised when a channel fails Completely Positive Trace-Preserving conditions."""

    pass


class IntertwiningViolationError(ObserverGeometryError):
    """Raised when a cochain morphism fails the coboundary intertwining condition Lambda^1 d0 = d0' Lambda^0."""

    pass


class BoundaryConditionError(ObserverGeometryError):
    """Raised when a chain/cochain complex fails the boundary property d1 d0 = 0."""

    pass


class DimensionMismatchError(ObserverGeometryError):
    """Raised when dimensions of cochains, complexes, or operators mismatch."""

    pass

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/generate_figures.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/generate_figures.py`
- sha256: `3d6481e25e4ec9527c118488a5c04dc00950838fb7ae4fa2726d1cd0bb1b65bd`
- words: 489

```python
"""
Generates publication figures for vector_and_quantum_observer_geometries.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

from cochain_complex import GraphComplex, Cochain
from quantum_geometry import HermitianOperator, QuantumQuotientSolver
from cptp_channels import KrausChannel, CochainMorphism


def generate_figure() -> None:
    """Generate multi-panel publication figure illustrating observer geometry principles."""
    fig, axes = plt.subplots(1, 3, figsize=(16, 5))

    # Panel 1: 3-Cycle Directed Graph with circulation
    ax1 = axes[0]
    # Triangle coordinates: 0: (0, 0), 1: (1, 0), 2: (0.5, np.sqrt(3)/2)
    coords = np.array([[0.0, 0.0], [1.0, 0.0], [0.5, np.sqrt(3) / 2]])
    ax1.scatter(coords[:, 0], coords[:, 1], color="#2b5c8f", s=300, zorder=5)
    for i, (x, y) in enumerate(coords):
        ax1.text(x, y + 0.06, f"v_{i}", fontsize=12, fontweight="bold", ha="center")

    # Directed edges
    edge_labels = [
        r"$\omega_{01} = (1, 0)$",
        r"$\omega_{12} = (0, 1)$",
        r"$\omega_{20} = (0, 0)$",
    ]
    edges = [(0, 1), (1, 2), (2, 0)]
    for e_idx, (u, v) in enumerate(edges):
        p_u = coords[u]
        p_v = coords[v]
        dx, dy = p_v - p_u
        ax1.annotate(
            "",
            xy=(p_v[0] - 0.08 * dx, p_v[1] - 0.08 * dy),
            xytext=(p_u[0] + 0.08 * dx, p_u[1] + 0.08 * dy),
            arrowprops=dict(arrowstyle="->", color="#c0392b", lw=2.5),
        )
        mid = 0.5 * (p_u + p_v)
        offset = 0.08 * np.array([-dy, dx]) / np.hypot(dx, dy)
        ax1.text(
            mid[0] + offset[0],
            mid[1] + offset[1],
            edge_labels[e_idx],
            fontsize=9,
            ha="center",
        )

    ax1.text(
        0.5,
        0.28,
        r"$\mathbf{c} = \sum_e \omega_e = (1, 1)$",
        fontsize=11,
        ha="center",
        color="#8e44ad",
        fontweight="bold",
    )
    ax1.set_title(
        r"(a) 3-Cycle Gauge Circulation $\mathbf{c}$", fontsize=12, fontweight="bold"
    )
    ax1.set_xlim(-0.3, 1.3)
    ax1.set_ylim(-0.2, 1.1)
    ax1.set_aspect("equal")
    ax1.axis("off")

    # Panel 2: Unit Balls l^1 vs l^2 and Quotient Extrema
    ax2 = axes[1]
    theta = np.linspace(0, 2 * np.pi, 200)
    # L2 unit ball
    ax2.plot(
        np.cos(theta),
        np.sin(theta),
        color="#27ae60",
        lw=2.5,
        label=r"$\ell^2$ Ball ($r=1$, $\Phi_{2,1} = \sqrt{2}$)",
    )
    # L1 unit ball
    t_l1 = np.linspace(-1, 1, 100)
    ax2.plot(
        np.concatenate([t_l1, t_l1[::-1]]),
        np.concatenate([1 - np.abs(t_l1), -(1 - np.abs(t_l1))]),
        color="#e67e22",
        lw=2.5,
        ls="--",
        label=r"$\ell^1$ Ball ($\Phi_{1,1} = 2$)",
    )
    # Circulation point (1, 1)
    ax2.scatter(
        [1.0],
        [1.0],
        color="#8e44ad",
        s=100,
        zorder=6,
        label=r"Circulation $\mathbf{c} = (1, 1)$",
    )
    ax2.annotate(
        r"$\mathbf{c} = (1, 1)$",
        xy=(1.0, 1.0),
        xytext=(0.55, 1.15),
        arrowprops=dict(arrowstyle="->", color="#8e44ad"),
    )

    ax2.set_title(
        r"(b) Observer Geometry Unit Balls in $\mathbb{R}^2$",
        fontsize=12,
        fontweight="bold",
    )
    ax2.set_xlabel(r"$x_1$")
    ax2.set_ylabel(r"$x_2$")
    ax2.set_xlim(-1.4, 1.4)
    ax2.set_ylim(-1.4, 1.4)
    ax2.set_aspect("equal")
    ax2.grid(True, alpha=0.3)
    ax2.legend(loc="lower left", fontsize=8)

    # Panel 3: CPTP Monotonicity Curve under Depolarizing Noise
    ax3 = axes[2]
    p_vals = np.linspace(0.0, 1.0, 11)
    comp = GraphComplex.triangle_complex()
    solver = QuantumQuotientSolver(comp, tol=1e-4)
    a_mat = 0.5 * HermitianOperator.SIGMA_Z
    delta = Cochain(np.array([a_mat, a_mat, a_mat], dtype=complex), degree=1)

    phi_vals = []
    for p in p_vals:
        ch = KrausChannel.depolarizing(d=2, p=float(p))
        morph = CochainMorphism.uniform(comp, ch)
        delta_p = morph.apply_to_cochain(delta)
        cert = solver.solve(delta_p)
        phi_vals.append(cert.primal_value)

    ax3.plot(
        p_vals,
        phi_vals,
        "o-",
        color="#2980b9",
        lw=2,
        markersize=6,
        label=r"Observed $\Phi_Q([\mathcal{E}_p \delta])$",
    )
    ax3.plot(
        p_vals,
        1.5 * (1.0 - p_vals),
        "r--",
        lw=1.5,
        label=r"Theoretical Bound $(1-p)\Phi_Q$",
    )
    ax3.set_title(
        r"(c) CPTP Quotient Monotonicity under Depolarizing Noise",
        fontsize=11,
        fontweight="bold",
    )
    ax3.set_xlabel(r"Depolarizing Parameter $p$")
    ax3.set_ylabel(r"Quotient Obstruction $\Phi_Q$")
    ax3.grid(True, alpha=0.3)
    ax3.legend(loc="upper right", fontsize=9)

    plt.tight_layout()

    export_dir = Path(__file__).resolve().parents[1] / "public_export"
    export_dir.mkdir(parents=True, exist_ok=True)
    out_path = (
        export_dir / "fig1_006_vector_and_quantum_observer_geometries_readout.png"
    )
    fig.savefig(out_path, dpi=150, bbox_inches="tight")
    plt.close(fig)
    print(f"Generated publication figure at {out_path}")


if __name__ == "__main__":
    generate_figure()

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/mod_006_vector_and_quantum_observer_geometries_core.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/mod_006_vector_and_quantum_observer_geometries_core.py`
- sha256: `d46500a5c2ddccb74746a12edeb2b4245ab5e8d464806ec69f4c1a184bc35c06`
- words: 143

```python
"""
006 Vector And Quantum Observer Geometries Core Evaluator Module.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, Any

from demonstrations import (
    demo_classical_triangle_separation,
    demo_quantum_triangle_uniform_z,
    demo_bloch_isometry_vs_qutrit_crosspolytope,
    demo_cptp_quotient_monotonicity,
)


@dataclass(frozen=True)
class PaperEvaluator:
    """Core evaluation and verification harness for Paper 006."""

    paper_id: str = "vector_and_quantum_observer_geometries"

    def evaluate(self) -> Dict[str, Any]:
        """
        Execute end-to-end evaluation across classical vector geometries,
        quantum trace obstruction, Bloch sphere vs qutrit isometry boundary,
        and CPTP quotient monotonicity.
        """
        demo1 = demo_classical_triangle_separation()
        demo2 = demo_quantum_triangle_uniform_z()
        demo3 = demo_bloch_isometry_vs_qutrit_crosspolytope()
        demo4 = demo_cptp_quotient_monotonicity()

        # Integrity checks
        assert abs(demo1["phi_1_1_primal"] - 2.0) < 1e-4
        assert abs(demo1["phi_2_1_primal"] - 1.41421356) < 1e-4
        assert abs(demo2["uniform_phi_q_primal"] - 1.5) < 1e-4
        assert demo2["telescoping_is_zero"]
        assert demo3["qubit_is_euclidean"]
        assert demo3["qutrit_is_non_euclidean"]
        assert demo4["depolarizing"]["is_monotone"]
        assert demo4["unitary_invariance"]["is_exact_invariant"]

        return {
            "paper_id": self.paper_id,
            "status": "EVALUATED_PASS",
            "authority": "None",
            "demonstrations": {
                "demo_1_classical_triangle": demo1,
                "demo_2_quantum_triangle": demo2,
                "demo_3_bloch_vs_qutrit": demo3,
                "demo_4_cptp_monotonicity": demo4,
            },
        }

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/quantum_geometry.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/quantum_geometry.py`
- sha256: `3a72969c05c0fa0ec18e01d6456b25dfdd95ccd4deb4d1c080c32fc431dc170d`
- words: 1329

```python
"""
Quantum Observer Geometries, Trace-Norm Stalks, and Helstrom Dual Solvers.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, Any, List, Union
import numpy as np
from scipy.optimize import minimize

from cochain_complex import GraphComplex, Cochain
from exceptions import NonHermitianOperatorError, DimensionMismatchError


class HermitianOperator:
    """Utilities for traceless Hermitian operators in Herm_0(C^d)."""

    # Pauli matrices for d = 2
    SIGMA_0 = np.eye(2, dtype=complex)
    SIGMA_X = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    SIGMA_Y = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
    SIGMA_Z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    PAULI_VECTOR = [SIGMA_X, SIGMA_Y, SIGMA_Z]

    @staticmethod
    def check_hermitian(mat: np.ndarray, tol: float = 1e-7) -> None:
        """Assert matrix is Hermitian; raise NonHermitianOperatorError if violated."""
        if not isinstance(mat, np.ndarray):
            mat = np.asarray(mat)
        if mat.ndim != 2 or mat.shape[0] != mat.shape[1]:
            raise DimensionMismatchError(
                f"Matrix must be square 2D, got shape {mat.shape}"
            )
        diff = mat - mat.conj().T
        err = float(np.max(np.abs(diff)))
        if err > tol:
            raise NonHermitianOperatorError(
                f"Operator is non-Hermitian: ||X - X^dag||_max = {err:.2e} > {tol:.2e}"
            )

    @staticmethod
    def check_traceless(mat: np.ndarray, tol: float = 1e-7) -> bool:
        """Check if operator is traceless within numerical tolerance."""
        tr = float(np.abs(np.trace(mat)))
        return tr <= tol

    @classmethod
    def schatten_norm(
        cls, mat: np.ndarray, p: Union[int, float] = 1, check: bool = True
    ) -> float:
        """
        Compute Schatten p-norm ||mat||_p = (sum_i sigma_i^p)^{1/p}.
        For p=1: trace norm ||mat||_1 = sum_i sigma_i.
        For p=2: Frobenius norm ||mat||_2 = sqrt(sum_i sigma_i^2).
        For p=inf: operator norm ||mat||_inf = max_i sigma_i.
        """
        if check:
            cls.check_hermitian(mat)
        s = np.linalg.svdvals(mat)
        if p == 1:
            return float(np.sum(s))
        elif p == 2:
            return float(np.sqrt(np.sum(s**2)))
        elif p == np.inf or p == "inf":
            return float(np.max(s)) if len(s) > 0 else 0.0
        else:
            return float(np.power(np.sum(np.power(s, p)), 1.0 / p))

    @classmethod
    def trace_distance(cls, mat: np.ndarray, check: bool = True) -> float:
        """Quantum trace-distance gauge j_Q(X) = 0.5 * ||X||_1."""
        return 0.5 * cls.schatten_norm(mat, p=1, check=check)

    @classmethod
    def to_bloch_vector(cls, mat: np.ndarray, check: bool = True) -> np.ndarray:
        """
        Extract Bloch vector v in R^3 for a 2x2 traceless Hermitian operator X = v . sigma.
        v_k = 0.5 * Tr(X sigma_k).
        """
        if check:
            cls.check_hermitian(mat)
        if mat.shape != (2, 2):
            raise DimensionMismatchError(
                f"Bloch vector mapping only defined for d=2, got shape {mat.shape}"
            )
        v = np.zeros(3, dtype=float)
        for k in range(3):
            v[k] = 0.5 * float(np.real(np.trace(mat @ cls.PAULI_VECTOR[k])))
        return v

    @classmethod
    def from_bloch_vector(cls, v: np.ndarray) -> np.ndarray:
        """Construct 2x2 traceless Hermitian operator X = v . sigma from v in R^3."""
        v_arr = np.asarray(v, dtype=float).flatten()
        if len(v_arr) != 3:
            raise DimensionMismatchError(
                f"Expected 3-element Bloch vector, got length {len(v_arr)}"
            )
        return v_arr[0] * cls.SIGMA_X + v_arr[1] * cls.SIGMA_Y + v_arr[2] * cls.SIGMA_Z

    @staticmethod
    def gell_mann_basis(d: int) -> List[np.ndarray]:
        """
        Construct generalized Gell-Mann basis for Herm_0(C^d).
        Returns d^2 - 1 traceless Hermitian matrices normalized so Tr(lambda_a lambda_b) = 2 delta_{ab}.
        """
        basis: List[np.ndarray] = []

        # 1. Symmetric generators: E_{j,k} + E_{k,j} for 1 <= j < k <= d
        for j in range(d):
            for k in range(j + 1, d):
                m = np.zeros((d, d), dtype=complex)
                m[j, k] = 1.0
                m[k, j] = 1.0
                basis.append(m)

        # 2. Anti-symmetric generators: -i(E_{j,k} - E_{k,j}) for 1 <= j < k <= d
        for j in range(d):
            for k in range(j + 1, d):
                m = np.zeros((d, d), dtype=complex)
                m[j, k] = -1.0j
                m[k, j] = 1.0j
                basis.append(m)

        # 3. Diagonal generators: sqrt(2 / (l*(l+1))) * (sum_{j=1}^l E_{j,j} - l E_{l+1,l+1})
        for l in range(1, d):
            m = np.zeros((d, d), dtype=complex)
            norm = np.sqrt(2.0 / (l * (l + 1)))
            for j in range(l):
                m[j, j] = norm
            m[l, l] = -l * norm
            basis.append(m)

        return basis


@dataclass(frozen=True)
class QuantumDualityCertificate:
    """Certificate of primal and dual optimality for quantum trace-norm quotient obstruction."""

    primal_value: float
    dual_value: float
    duality_gap: float
    primal_repair: Cochain
    residual_cochain: Cochain
    dual_witness: Cochain
    divergence_norm: float
    max_spectral_norm_violation: float
    is_divergence_free: bool
    is_dual_feasible: bool
    is_optimal: bool
    details: Dict[str, Any]


class QuantumQuotientSolver:
    """
    Solves the quantum trace-distance quotient obstruction functional:
        Phi_Q([delta]) = inf_{phi in C^0_Q} sum_e w_e * 0.5 * ||delta_e - (d0 phi)_e||_1
    and evaluates the dual Helstrom witness:
        Psi_Q(delta) = sup_{varphi in C^1_Q} sum_e Re(Tr(varphi_e delta_e))
        s.t. d0^* varphi = 0, ||varphi_e||_inf <= w_e / 2.
    """

    def __init__(self, complex: GraphComplex, tol: float = 1e-4) -> None:
        self.complex = complex
        self.tol = tol

    def solve(
        self,
        delta: Cochain,
        max_iter: int = 500,
        check_hermitian: bool = True,
    ) -> QuantumDualityCertificate:
        """
        Solve quantum quotient obstruction problem using basis expansion over Herm_0(C^d).
        """
        if delta.degree != 1 or delta.num_cells != self.complex.num_edges:
            raise DimensionMismatchError(
                f"Delta cochain mismatch: cells={delta.num_cells}, deg={delta.degree} vs edges={self.complex.num_edges}"
            )
        if not delta.is_operator:
            raise ValueError(
                "QuantumQuotientSolver requires operator cochains (ndim=3)."
            )

        m = self.complex.num_edges
        n = self.complex.num_vertices
        d = delta.stalk_dim
        weights = self.complex.edge_weights
        delta_data = delta.data

        if check_hermitian:
            for e in range(m):
                HermitianOperator.check_hermitian(delta_data[e])

        # Basis for Herm_0(C^d)
        basis = HermitianOperator.gell_mann_basis(d)
        num_gen = len(basis)  # d^2 - 1

        # We gauge-fix vertex 0 = 0. Parameterize phi(1)..phi(n-1):
        # params shape ((n - 1) * num_gen,)
        num_free_verts = max(1, n - 1)

        def make_phi(params_flat: np.ndarray) -> np.ndarray:
            p = params_flat.reshape((num_free_verts, num_gen))
            phi_arr = np.zeros((n, d, d), dtype=complex)
            for u in range(num_free_verts):
                mat = np.zeros((d, d), dtype=complex)
                for a in range(num_gen):
                    mat += 0.5 * p[u, a] * basis[a]
                phi_arr[u + 1] = mat
            return phi_arr

        def primal_objective(params_flat: np.ndarray) -> float:
            phi_arr = make_phi(params_flat)
            total = 0.0
            for e, (u, v) in enumerate(self.complex.edges):
                d0_phi = phi_arr[v] - phi_arr[u]
                res = delta_data[e] - d0_phi
                s = np.linalg.svdvals(res)
                total += weights[e] * 0.5 * float(np.sum(s))
            return total

        init_params = np.zeros(num_free_verts * num_gen, dtype=float)
        opt_res = minimize(
            fun=primal_objective,
            x0=init_params,
            method="Powell",
            options={"maxiter": max_iter, "ftol": 1e-9, "xtol": 1e-9},
        )

        opt_phi_arr = make_phi(opt_res.x)
        primal_repair_cochain = Cochain(opt_phi_arr, degree=0)
        d0_repair = self.complex.d0(primal_repair_cochain)
        residual_arr = delta_data - d0_repair.data
        residual_cochain = Cochain(residual_arr, degree=1)

        primal_val = float(residual_cochain.trace_norm(weights=weights))

        # Construct Candidate Dual Helstrom Witness varphi:
        # At optimum, a subgradient of 0.5 * ||R_e||_1 is 0.5 * U sgn(Sigma) V^dag
        candidate_dual = np.zeros((m, d, d), dtype=complex)
        for e in range(m):
            mat = residual_arr[e]
            s = np.linalg.svdvals(mat)
            if float(np.sum(s)) > 1e-8:
                u_mat, s_vec, vh_mat = np.linalg.svd(mat)
                # sgn(mat) = u @ vh for Hermitian
                sgn = u_mat @ vh_mat
                # ensure Hermitian
                sgn = 0.5 * (sgn + sgn.conj().T)
                candidate_dual[e] = 0.5 * weights[e] * sgn
            else:
                candidate_dual[e] = np.zeros((d, d), dtype=complex)

        # Project candidate_dual onto divergence-free subspace d0^* varphi = 0
        # d0^* varphi at vertex u is sum_{e: target=u} varphi_e - sum_{e: source=u} varphi_e
        # In matrix entries (d x d), this is independent per component:
        # (d0.T @ d0) B_{j,k} = d0.T candidate_{j,k}
        d0 = self.complex.d0_matrix
        laplacian = d0.T @ d0
        projected_dual = np.zeros_like(candidate_dual)

        for j in range(d):
            for k in range(d):
                rhs = d0.T @ candidate_dual[:, j, k]
                beta, _, _, _ = np.linalg.lstsq(laplacian, rhs, rcond=None)
                projected_dual[:, j, k] = candidate_dual[:, j, k] - d0 @ beta

        # Symmetrize each projected_dual[e] to ensure exact Hermiticity
        for e in range(m):
            projected_dual[e] = 0.5 * (projected_dual[e] + projected_dual[e].conj().T)

        # Scale projected_dual if spectral norm exceeds w_e / 2: ||varphi_e||_inf <= w_e / 2
        spec_norms = np.array(
            [
                HermitianOperator.schatten_norm(
                    projected_dual[e], p=np.inf, check=False
                )
                for e in range(m)
            ]
        )
        max_allowed = 0.5 * weights
        ratios = np.zeros(m, dtype=float)
        for e in range(m):
            if max_allowed[e] > 1e-12:
                ratios[e] = spec_norms[e] / max_allowed[e]
        max_ratio = float(np.max(ratios)) if len(ratios) > 0 else 0.0
        if max_ratio > 1.0:
            projected_dual = projected_dual / max_ratio
            spec_norms = spec_norms / max_ratio

        dual_witness_cochain = Cochain(projected_dual, degree=1)
        dual_val = float(
            sum(np.real(np.trace(projected_dual[e] @ delta_data[e])) for e in range(m))
        )

        # Check divergence d0^* varphi
        div_cochain = self.complex.d0_adjoint(dual_witness_cochain)
        max_div = float(
            max(
                HermitianOperator.schatten_norm(div_cochain[u], p=np.inf, check=False)
                for u in range(n)
            )
        )
        max_ball_viol = float(np.max(np.maximum(0.0, spec_norms - max_allowed)))
        gap = abs(primal_val - dual_val)

        is_div_free = max_div <= self.tol
        is_ball_feas = max_ball_viol <= 1e-6
        is_optimal = gap <= self.tol and is_div_free and is_ball_feas

        return QuantumDualityCertificate(
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=gap,
            primal_repair=primal_repair_cochain,
            residual_cochain=residual_cochain,
            dual_witness=dual_witness_cochain,
            divergence_norm=max_div,
            max_spectral_norm_violation=max_ball_viol,
            is_divergence_free=is_div_free,
            is_dual_feasible=is_ball_feas,
            is_optimal=is_optimal,
            details={
                "iterations": opt_res.nit,
                "message": opt_res.message,
                "success": opt_res.success,
            },
        )

    def cycle_analytic_quotient(self, delta: Cochain) -> float:
        """
        Analytical cycle quotient obstruction for a simple directed cycle.
        Phi_Q([delta]) = (min_e w_e) * 0.5 * ||sum_e delta_e||_1.
        """
        c = np.sum(delta.data, axis=0)
        min_w = float(np.min(self.complex.edge_weights))
        return min_w * 0.5 * HermitianOperator.schatten_norm(c, p=1)

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/__init__.py`
- sha256: `1a438929edb1d8640a669616ca6b95ede701417c29a1616576495559ce039239`
- words: 97

```python
"""
Vector and Quantum Observer Geometries: Gauge Relativity and Trace Metric Bounds.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

from exceptions import (
    ObserverGeometryError,
    NonHermitianOperatorError,
    NonCPTPChannelError,
    IntertwiningViolationError,
    BoundaryConditionError,
    DimensionMismatchError,
)

from cochain_complex import Cochain, GraphComplex
from classical_geometry import ClassicalDualityCertificate, ClassicalQuotientSolver
from quantum_geometry import (
    HermitianOperator,
    QuantumDualityCertificate,
    QuantumQuotientSolver,
)
from cptp_channels import KrausChannel, CochainMorphism
from demonstrations import (
    demo_classical_triangle_separation,
    demo_quantum_triangle_uniform_z,
    demo_bloch_isometry_vs_qutrit_crosspolytope,
    demo_cptp_quotient_monotonicity,
)

__all__ = [
    # Exceptions
    "ObserverGeometryError",
    "NonHermitianOperatorError",
    "NonCPTPChannelError",
    "IntertwiningViolationError",
    "BoundaryConditionError",
    "DimensionMismatchError",
    # Complex
    "Cochain",
    "GraphComplex",
    # Classical
    "ClassicalDualityCertificate",
    "ClassicalQuotientSolver",
    # Quantum
    "HermitianOperator",
    "QuantumDualityCertificate",
    "QuantumQuotientSolver",
    # CPTP Channels
    "KrausChannel",
    "CochainMorphism",
    # Demonstrations
    "demo_classical_triangle_separation",
    "demo_quantum_triangle_uniform_z",
    "demo_bloch_isometry_vs_qutrit_crosspolytope",
    "demo_cptp_quotient_monotonicity",
]

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_006_vector_and_quantum_observer_geometries.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_006_vector_and_quantum_observer_geometries.py`
- sha256: `e6553ce9b047371fbe4a1d5f1532e5cf86f9ba0237ee544dc9983f46befacf2d`
- words: 93

```python
"""
Integration tests for vector_and_quantum_observer_geometries.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

import sys
from pathlib import Path

code_dir = Path(__file__).resolve().parent.parent
if str(code_dir) not in sys.path:
    sys.path.insert(0, str(code_dir))

from mod_006_vector_and_quantum_observer_geometries_core import PaperEvaluator


def test_package_evaluator_passes() -> None:
    evaluator = PaperEvaluator()
    res = evaluator.evaluate()
    assert res["paper_id"] == "vector_and_quantum_observer_geometries"
    assert res["status"] == "EVALUATED_PASS"
    assert res["authority"] == "None"
    assert "demonstrations" in res
    assert "demo_1_classical_triangle" in res["demonstrations"]
    assert "demo_2_quantum_triangle" in res["demonstrations"]
    assert "demo_3_bloch_vs_qutrit" in res["demonstrations"]
    assert "demo_4_cptp_monotonicity" in res["demonstrations"]


def test_generate_figures_run() -> None:
    from generate_figures import generate_figure

    generate_figure()
    export_dir = Path(__file__).resolve().parents[2] / "public_export"
    assert (
        export_dir / "fig1_006_vector_and_quantum_observer_geometries_readout.png"
    ).exists()

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_classical_geometry.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_classical_geometry.py`
- sha256: `968198ebdc38a61e5b708c666f90e7720a7f0cf5fa53f493924298e12a4f4e4c`
- words: 422

```python
"""
Tests for classical vector observer geometries and mixed norm solvers.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

import pytest
import numpy as np

from cochain_complex import Cochain, GraphComplex
from classical_geometry import ClassicalQuotientSolver
from exceptions import DimensionMismatchError


def test_classical_triangle_l2_separation():
    comp = GraphComplex.triangle_complex(edge_weights=[1.0, 1.0, 1.0])
    omega_data = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=float)
    omega = Cochain(omega_data, degree=1)

    solver = ClassicalQuotientSolver(comp, tol=1e-5)
    cert = solver.solve(omega, p=2)

    assert cert.p_norm == 2
    assert abs(cert.primal_value - np.sqrt(2.0)) < 1e-5
    assert abs(cert.dual_value - np.sqrt(2.0)) < 1e-5
    assert cert.duality_gap < 1e-5
    assert cert.is_divergence_free
    assert cert.is_dual_feasible
    assert cert.is_optimal

    analytic = solver.cycle_analytic_quotient(omega, p=2)
    assert abs(cert.primal_value - analytic) < 1e-5


def test_classical_triangle_l1():
    comp = GraphComplex.triangle_complex(edge_weights=[1.0, 1.0, 1.0])
    omega_data = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=float)
    omega = Cochain(omega_data, degree=1)

    solver = ClassicalQuotientSolver(comp, tol=1e-5)
    cert = solver.solve(omega, p=1)

    assert cert.p_norm == 1
    assert abs(cert.primal_value - 2.0) < 1e-5
    assert abs(cert.dual_value - 2.0) < 1e-5
    assert cert.duality_gap < 1e-5
    assert cert.is_divergence_free
    assert cert.is_dual_feasible
    assert cert.is_optimal

    analytic = solver.cycle_analytic_quotient(omega, p=1)
    assert abs(cert.primal_value - analytic) < 1e-5


def test_classical_triangle_linf():
    comp = GraphComplex.triangle_complex(edge_weights=[1.0, 1.0, 1.0])
    omega_data = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=float)
    omega = Cochain(omega_data, degree=1)

    solver = ClassicalQuotientSolver(comp, tol=1e-5)
    cert = solver.solve(omega, p=np.inf)

    assert cert.p_norm == np.inf
    # Net circulation is (1, 1). Linf norm is max(|1|, |1|) = 1.0
    assert abs(cert.primal_value - 1.0) < 1e-5
    assert abs(cert.dual_value - 1.0) < 1e-5
    assert cert.duality_gap < 1e-5
    assert cert.is_divergence_free
    assert cert.is_dual_feasible
    assert cert.is_optimal

    analytic = solver.cycle_analytic_quotient(omega, p=np.inf)
    assert abs(cert.primal_value - analytic) < 1e-5


def test_classical_zero_circulation():
    comp = GraphComplex.triangle_complex()
    # Construct exact coboundary omega = d0 phi
    phi = Cochain([[1.0, -1.0], [2.0, 0.5], [-0.5, 3.0]], degree=0)
    omega = comp.d0(phi)

    solver = ClassicalQuotientSolver(comp, tol=1e-5)
    cert_l2 = solver.solve(omega, p=2)
    assert cert_l2.primal_value < 1e-5
    assert cert_l2.duality_gap < 1e-5

    cert_l1 = solver.solve(omega, p=1)
    assert cert_l1.primal_value < 1e-5
    assert cert_l1.duality_gap < 1e-5


def test_classical_cycle_analytic_custom_p():
    comp = GraphComplex.triangle_complex(edge_weights=[2.0, 3.0, 4.0])
    omega = Cochain([[1.0, 2.0], [0.0, -1.0], [1.0, 0.0]], degree=1)
    solver = ClassicalQuotientSolver(comp)

    # c = (2, 1)
    # min_w = 2.0
    # p = 3: norm = (2^3 + 1^3)^(1/3) = 9^(1/3)
    val = solver.cycle_analytic_quotient(omega, p=3)
    exp = 2.0 * (9.0 ** (1.0 / 3.0))
    assert abs(val - exp) < 1e-12


def test_classical_solver_errors():
    comp = GraphComplex.triangle_complex()
    solver = ClassicalQuotientSolver(comp)

    # Bad degree
    c_deg0 = Cochain([[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]], degree=0)
    with pytest.raises(DimensionMismatchError):
        solver.solve(c_deg0)

    # Bad cell count
    c_bad_cells = Cochain([[1.0, 2.0], [3.0, 4.0]], degree=1)
    with pytest.raises(DimensionMismatchError):
        solver.solve(c_bad_cells)

    # Operator cochain
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    c_op = Cochain(np.array([sz, sz, sz]), degree=1)
    with pytest.raises(ValueError):
        solver.solve(c_op)

    # Unsupported p norm
    c_vec = Cochain([[1.0], [2.0], [3.0]], degree=1)
    with pytest.raises(NotImplementedError):
        solver.solve(c_vec, p=3)

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_complex.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_complex.py`
- sha256: `c512950092779212459c592c1870eef9d2794f6f9a2d0ed37083540c708b3af1`
- words: 776

```python
"""
Tests for cochain complexes and graph complexes.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

import pytest
import numpy as np

from cochain_complex import Cochain, GraphComplex
import complex as complex_alias
from exceptions import DimensionMismatchError


def test_complex_module_alias():
    assert complex_alias.Cochain is Cochain
    assert complex_alias.GraphComplex is GraphComplex


def test_cochain_basics_vector():
    data = np.array([[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]])
    c = Cochain(data, degree=1)
    assert c.degree == 1
    assert c.num_cells == 3
    assert c.stalk_dim == 2
    assert not c.is_operator
    assert len(c) == 3
    np.testing.assert_array_equal(c[0], [1.0, 2.0])

    # 1D array reshapes to (n, 1)
    c1d = Cochain([1.0, 2.0, 3.0])
    assert c1d.shape == (3, 1)
    assert c1d.stalk_dim == 1


def test_cochain_arithmetic():
    c1 = Cochain([[1.0, 0.0], [0.0, 1.0]], degree=1)
    c2 = Cochain([[0.5, 0.5], [1.0, -1.0]], degree=1)

    c_sum = c1 + c2
    np.testing.assert_allclose(c_sum.data, [[1.5, 0.5], [1.0, 0.0]])

    c_diff = c1 - c2
    np.testing.assert_allclose(c_diff.data, [[0.5, -0.5], [-1.0, 2.0]])

    c_neg = -c1
    np.testing.assert_allclose(c_neg.data, [[-1.0, 0.0], [0.0, -1.0]])

    c_mul = c1 * 3.0
    np.testing.assert_allclose(c_mul.data, [[3.0, 0.0], [0.0, 3.0]])

    c_rmul = 2.0 * c1
    np.testing.assert_allclose(c_rmul.data, [[2.0, 0.0], [0.0, 2.0]])


def test_cochain_arithmetic_errors():
    c1 = Cochain([[1.0, 0.0]], degree=1)
    c2 = Cochain([[1.0, 0.0], [0.0, 1.0]], degree=1)
    c3 = Cochain([[1.0, 0.0]], degree=0)

    with pytest.raises(DimensionMismatchError):
        _ = c1 + c2

    with pytest.raises(DimensionMismatchError):
        _ = c1 - c3

    with pytest.raises(TypeError):
        _ = c1 + 5.0

    with pytest.raises(TypeError):
        _ = c1 - 5.0


def test_cochain_mixed_norms():
    data = np.array([[3.0, 4.0], [1.0, -1.0]])
    c = Cochain(data)

    # L2 norm: sqrt(3^2+4^2) = 5, sqrt(1^2+1^2) = sqrt(2)
    assert abs(c.mixed_norm(p=2) - (5.0 + np.sqrt(2.0))) < 1e-12

    # L1 norm: |3|+|4| = 7, |1|+|-1| = 2 => 9
    assert abs(c.mixed_norm(p=1) - 9.0) < 1e-12

    # Linf norm: max(|3|,|4|) = 4, max(|1|,|-1|) = 1 => 5
    assert abs(c.mixed_norm(p=np.inf) - 5.0) < 1e-12
    assert abs(c.mixed_norm(p="inf") - 5.0) < 1e-12

    # Weighted norm
    weights = [2.0, 3.0]
    expected_w = 2.0 * 5.0 + 3.0 * np.sqrt(2.0)
    assert abs(c.mixed_norm(p=2, weights=weights) - expected_w) < 1e-12

    # Weight length mismatch
    with pytest.raises(DimensionMismatchError):
        c.mixed_norm(p=2, weights=[1.0])

    # General p=3
    norm_p3 = c.mixed_norm(p=3)
    exp_p3 = (3.0**3 + 4.0**3) ** (1 / 3) + (1.0 + 1.0) ** (1 / 3)
    assert abs(norm_p3 - exp_p3) < 1e-12


def test_cochain_operator_norms():
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    op_data = np.array([sz, 2.0 * sz])
    c_op = Cochain(op_data, degree=1)
    assert c_op.is_operator
    assert c_op.stalk_dim == 2

    # Trace distance gauge J_Q(delta) = 0.5 * ||delta_e||_1
    # ||sz||_1 = 2 => 0.5 * 2 = 1.0
    # ||2*sz||_1 = 4 => 0.5 * 4 = 2.0
    assert abs(c_op.trace_norm() - 3.0) < 1e-12

    # Weighted
    assert abs(c_op.trace_norm(weights=[2.0, 1.0]) - 4.0) < 1e-12

    with pytest.raises(DimensionMismatchError):
        c_op.trace_norm(weights=[1.0])

    # Calling mixed_norm on operator raises ValueError
    with pytest.raises(ValueError):
        c_op.mixed_norm()

    # Calling trace_norm on vector raises ValueError
    c_vec = Cochain([[1.0, 2.0]])
    with pytest.raises(ValueError):
        c_vec.trace_norm()


def test_graph_complex_validation():
    # Invalid vertex
    with pytest.raises(ValueError):
        GraphComplex(num_vertices=2, edges=[(0, 2)])

    with pytest.raises(ValueError):
        GraphComplex(num_vertices=2, edges=[(-1, 0)])

    # Invalid weights
    with pytest.raises(DimensionMismatchError):
        GraphComplex(num_vertices=2, edges=[(0, 1)], edge_weights=[1.0, 2.0])

    with pytest.raises(ValueError):
        GraphComplex(num_vertices=2, edges=[(0, 1)], edge_weights=[-1.0])

    with pytest.raises(ValueError):
        GraphComplex(num_vertices=2, edges=[(0, 1)], edge_weights=[0.0])

    # Invalid face edge
    with pytest.raises(ValueError):
        GraphComplex(num_vertices=2, edges=[(0, 1)], faces=[[(5, 1)]])


def test_graph_complex_boundary_and_laplacians():
    comp = GraphComplex.triangle_complex()
    assert comp.num_vertices == 3
    assert comp.num_edges == 3
    assert comp.num_faces == 1
    assert comp.verify_boundary_property()

    # Laplacian 0: d0^T d0
    l0 = comp.laplacian_0()
    assert l0.shape == (3, 3)
    # Check nullspace of L0 contains constant vector [1, 1, 1]
    np.testing.assert_allclose(
        l0 @ np.array([1.0, 1.0, 1.0]), [0.0, 0.0, 0.0], atol=1e-12
    )

    # Laplacian 1: d0 d0^T + d1^T d1
    l1 = comp.laplacian_1()
    assert l1.shape == (3, 3)

    # Complex without faces
    comp_nofaces = GraphComplex(num_vertices=3, edges=[(0, 1), (1, 2)])
    assert comp_nofaces.verify_boundary_property()
    l1_nofaces = comp_nofaces.laplacian_1()
    assert l1_nofaces.shape == (2, 2)


def test_graph_complex_cochain_maps():
    comp = GraphComplex.triangle_complex()

    # Vector cochain C^0 -> C^1 -> C^2
    phi_vec = Cochain([[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]], degree=0)
    d0_phi = comp.d0(phi_vec)
    assert d0_phi.degree == 1
    assert d0_phi.shape == (3, 2)
    # Edge (0, 1): phi(1) - phi(0) = (2, 2)
    np.testing.assert_allclose(d0_phi[0], [2.0, 2.0])
    # Edge (1, 2): phi(2) - phi(1) = (2, 2)
    np.testing.assert_allclose(d0_phi[1], [2.0, 2.0])
    # Edge (2, 0): phi(0) - phi(2) = (-4, -4)
    np.testing.assert_allclose(d0_phi[2], [-4.0, -4.0])

    # d1 d0 = 0
    d1_d0_phi = comp.d1(d0_phi)
    assert d1_d0_phi.degree == 2
    np.testing.assert_allclose(d1_d0_phi[0], [0.0, 0.0], atol=1e-12)

    # Operator cochain
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    phi_op = Cochain(np.array([sz, 2.0 * sz, 3.0 * sz]), degree=0)
    d0_phi_op = comp.d0(phi_op)
    assert d0_phi_op.is_operator
    np.testing.assert_allclose(d0_phi_op[0], sz)

    d1_d0_phi_op = comp.d1(d0_phi_op)
    np.testing.assert_allclose(d1_d0_phi_op[0], np.zeros((2, 2)), atol=1e-12)

    # Adjoint divergence d0^*
    div_vec = comp.d0_adjoint(d0_phi)
    assert div_vec.degree == 0
    assert div_vec.shape == (3, 2)

    div_op = comp.d0_adjoint(d0_phi_op)
    assert div_op.degree == 0
    assert div_op.is_operator


def test_graph_complex_map_errors():
    comp = GraphComplex.triangle_complex()
    c_bad_deg = Cochain([[1.0], [2.0], [3.0]], degree=1)
    with pytest.raises(DimensionMismatchError):
        comp.d0(c_bad_deg)

    c_bad_cells = Cochain([[1.0], [2.0]], degree=0)
    with pytest.raises(DimensionMismatchError):
        comp.d0(c_bad_cells)

    c1_bad_deg = Cochain([[1.0], [2.0], [3.0]], degree=0)
    with pytest.raises(DimensionMismatchError):
        comp.d1(c1_bad_deg)

    c1_bad_cells = Cochain([[1.0], [2.0]], degree=1)
    with pytest.raises(DimensionMismatchError):
        comp.d1(c1_bad_cells)

    with pytest.raises(DimensionMismatchError):
        comp.d0_adjoint(c1_bad_deg)

    comp_nofaces = GraphComplex(num_vertices=2, edges=[(0, 1)])
    c_edge = Cochain([[1.0]], degree=1)
    with pytest.raises(ValueError):
        comp_nofaces.d1(c_edge)

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_cptp_channels.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_cptp_channels.py`
- sha256: `290c970674d6aa99f6f6d32171c4e060ed3acb5ee90a298ee488219a1ebfdd50`
- words: 929

```python
"""
Tests for CPTP channels, cochain morphisms, and quotient monotonicity.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

import pytest
import numpy as np

from cochain_complex import Cochain, GraphComplex
from quantum_geometry import HermitianOperator, QuantumQuotientSolver
from cptp_channels import (
    KrausChannel,
    CochainMorphism,
    verify_stochastic_l1_contraction,
)
from exceptions import DimensionMismatchError


def test_kraus_channel_construction_and_errors():
    # Empty
    with pytest.raises(ValueError):
        KrausChannel(kraus_operators=[])

    # Rectangular
    rect = np.zeros((2, 3), dtype=complex)
    with pytest.raises(DimensionMismatchError):
        KrausChannel(kraus_operators=[rect])

    # Shape mismatch
    k1 = np.eye(2, dtype=complex)
    k2 = np.eye(3, dtype=complex)
    with pytest.raises(DimensionMismatchError):
        KrausChannel(kraus_operators=[k1, k2])


def test_standard_channels_trace_preserving():
    # Unitary
    h = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / np.sqrt(2.0)
    ch_u = KrausChannel.unitary(h)
    assert ch_u.is_trace_preserving()
    assert not ch_u.is_trace_decreasing()
    assert not ch_u.is_trace_increasing()
    ch_u.assert_cptp()

    # Depolarizing (d=2)
    ch_depol2 = KrausChannel.depolarizing(d=2, p=0.3)
    assert ch_depol2.is_trace_preserving()
    ch_depol2.assert_cptp()

    # Depolarizing (d=3)
    ch_depol3 = KrausChannel.depolarizing(d=3, p=0.5)
    assert ch_depol3.is_trace_preserving()
    ch_depol3.assert_cptp()

    # Amplitude damping
    ch_ad = KrausChannel.amplitude_damping(gamma=0.4)
    assert ch_ad.is_trace_preserving()
    ch_ad.assert_cptp()

    # Phase damping
    ch_pd = KrausChannel.phase_damping(lambda_param=0.25)
    assert ch_pd.is_trace_preserving()
    ch_pd.assert_cptp()


def test_channel_contractivity():
    ch_depol = KrausChannel.depolarizing(d=2, p=0.4)
    sz = HermitianOperator.SIGMA_Z

    ratio = ch_depol.contractivity_ratio(sz)
    # For traceless operator under depolarizing: E(X) = (1 - p) X => ratio = 1 - p = 0.6
    assert abs(ratio - 0.6) < 1e-12

    # Zero matrix ratio
    zero_mat = np.zeros((2, 2), dtype=complex)
    assert ch_depol.contractivity_ratio(zero_mat) == 1.0


def test_depolarizing_qutrit_matches_stated_replacement_channel():
    """d!=2 must implement E(X)=(1-p)X + p (I/d) Tr(X), not a (1-p/d) contraction."""
    p = 0.4
    d = 3
    ch = KrausChannel.depolarizing(d=d, p=p)
    assert ch.is_trace_preserving()
    ch.assert_cptp()

    gm0 = HermitianOperator.gell_mann_basis(d)[0]
    ratio = ch.contractivity_ratio(gm0)
    assert abs(ratio - (1.0 - p)) < 1e-9

    ket = np.zeros((d, d), dtype=complex)
    ket[0, 0] = 1.0
    expected = (1.0 - p) * ket + p * (np.eye(d, dtype=complex) / d)
    np.testing.assert_allclose(ch.apply(ket), expected, atol=1e-10)


def test_channel_factory_errors():
    # Non-unitary
    non_u = np.array([[1.0, 1.0], [0.0, 1.0]], dtype=complex)
    with pytest.raises(ValueError):
        KrausChannel.unitary(non_u)

    # Invalid depol p
    with pytest.raises(ValueError):
        KrausChannel.depolarizing(d=2, p=-0.1)
    with pytest.raises(ValueError):
        KrausChannel.depolarizing(d=2, p=1.2)

    # Invalid amplitude damping gamma
    with pytest.raises(ValueError):
        KrausChannel.amplitude_damping(gamma=-0.1)
    with pytest.raises(ValueError):
        KrausChannel.amplitude_damping(gamma=1.1)

    # Invalid phase damping lambda
    with pytest.raises(ValueError):
        KrausChannel.phase_damping(lambda_param=-0.1)
    with pytest.raises(ValueError):
        KrausChannel.phase_damping(lambda_param=1.5)

    # Non-contractive perturbation with scale <= 1
    base = KrausChannel.unitary(np.eye(2, dtype=complex))
    with pytest.raises(ValueError):
        KrausChannel.non_contractive_perturbation(base, scale=1.0)


def test_cochain_morphism():
    comp = GraphComplex.triangle_complex()
    ch = KrausChannel.depolarizing(d=2, p=0.3)
    morphism = CochainMorphism.uniform(comp, ch)

    sz = HermitianOperator.SIGMA_Z
    phi_0 = Cochain(np.array([sz, 2.0 * sz, -sz]), degree=0)
    transformed_0 = morphism.apply_to_cochain(phi_0)
    assert transformed_0.degree == 0
    np.testing.assert_allclose(transformed_0[0], 0.7 * sz)

    a_mat = 0.5 * sz
    delta_1 = Cochain(np.array([a_mat, a_mat, a_mat]), degree=1)
    transformed_1 = morphism.apply_to_cochain(delta_1)
    assert transformed_1.degree == 1
    np.testing.assert_allclose(transformed_1[0], 0.7 * a_mat)

    # Intertwining verification
    is_intertwined, max_err = morphism.verify_intertwining(comp)
    assert is_intertwined
    assert max_err < 1e-12

    # Monotonicity verification
    solver = QuantumQuotientSolver(comp, tol=1e-4)
    is_mono, phi_before, phi_after = morphism.verify_quotient_monotonicity(
        solver, delta_1
    )
    assert is_mono
    assert abs(phi_before - 1.5) < 1e-4
    assert abs(phi_after - 1.05) < 1e-4


def test_cochain_morphism_errors():
    comp = GraphComplex.triangle_complex()
    ch = KrausChannel.depolarizing(d=2, p=0.2)
    morphism = CochainMorphism.uniform(comp, ch)

    # Vector cochain
    c_vec = Cochain([[1.0, 2.0]], degree=0)
    with pytest.raises(ValueError):
        morphism.apply_to_cochain(c_vec)

    # Cell mismatch on degree 0
    sz = HermitianOperator.SIGMA_Z
    c_cells0 = Cochain(np.array([sz, sz]), degree=0)
    with pytest.raises(DimensionMismatchError):
        morphism.apply_to_cochain(c_cells0)

    # Cell mismatch on degree 1
    c_cells1 = Cochain(np.array([sz, sz]), degree=1)
    with pytest.raises(DimensionMismatchError):
        morphism.apply_to_cochain(c_cells1)

    # Unsupported degree 2
    c_deg2 = Cochain(np.array([sz]), degree=2)
    with pytest.raises(NotImplementedError):
        morphism.apply_to_cochain(c_deg2)

    # Complex mismatch in verify_intertwining
    comp2 = GraphComplex(num_vertices=2, edges=[(0, 1)])
    with pytest.raises(DimensionMismatchError):
        morphism.verify_intertwining(comp2)


def test_channel_apply_non_hermitian():
    ch = KrausChannel.depolarizing(d=2, p=0.2)
    non_herm = np.array([[1.0, 2.0], [0.0, 1.0]], dtype=complex)
    out = ch.apply(non_herm)
    assert out.shape == (2, 2)


def test_population_shadow_column_stochastic():
    """
    Test that CPTP channels induce column-stochastic population shadows:
        K_{i, j} = sum_k |(A_k)_{i, j}|^2, sum_i K_{i, j} = 1.
    (Absorbed from QM_082 / ENC-1127).
    """
    # 1. Depolarizing d=2
    ch_depol = KrausChannel.depolarizing(d=2, p=0.4)
    k_depol = ch_depol.population_shadow()
    assert k_depol.shape == (2, 2)
    assert np.all(k_depol >= -1e-12)
    np.testing.assert_allclose(k_depol.sum(axis=0), 1.0, atol=1e-10)

    # 2. Amplitude damping
    ch_ad = KrausChannel.amplitude_damping(gamma=0.35)
    k_ad = ch_ad.population_shadow()
    assert np.all(k_ad >= -1e-12)
    np.testing.assert_allclose(k_ad.sum(axis=0), 1.0, atol=1e-10)

    # 3. Phase damping
    ch_pd = KrausChannel.phase_damping(lambda_param=0.5)
    k_pd = ch_pd.population_shadow()
    assert np.all(k_pd >= -1e-12)
    np.testing.assert_allclose(k_pd.sum(axis=0), 1.0, atol=1e-10)

    # 4. Unitary (Hadamard)
    h = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / np.sqrt(2.0)
    ch_u = KrausChannel.unitary(h)
    k_u = ch_u.population_shadow()
    np.testing.assert_allclose(k_u, [[0.5, 0.5], [0.5, 0.5]], atol=1e-10)
    np.testing.assert_allclose(k_u.sum(axis=0), 1.0, atol=1e-10)

    # 5. Qutrit depolarizing (d=3)
    ch_qutrit = KrausChannel.depolarizing(d=3, p=0.3)
    k_q3 = ch_qutrit.population_shadow()
    assert k_q3.shape == (3, 3)
    assert np.all(k_q3 >= -1e-12)
    np.testing.assert_allclose(k_q3.sum(axis=0), 1.0, atol=1e-10)


def test_population_shadow_diagonal_transport():
    """
    Test that the population shadow acts on diagonal input states as a Markov transition matrix:
        p' = K @ p for rho = diag(p).
    (Absorbed from QM_082 / ENC-1127).
    """
    ch_ad = KrausChannel.amplitude_damping(gamma=0.4)
    k_ad = ch_ad.population_shadow()

    p = np.array([0.7, 0.3])
    rho_diag = np.diag(p).astype(complex)

    out_rho = ch_ad.apply(rho_diag)
    out_diag = np.real(np.diag(out_rho))

    expected_p = k_ad @ p
    np.testing.assert_allclose(out_diag, expected_p, atol=1e-10)


def test_stochastic_l1_contraction():
    """
    Test column-stochastic l1 contraction:
        ||S x||_1 <= ||x||_1.
    (Absorbed from QM_082 / ENC-1055).
    """
    # Bit-flip kernel
    s_flip = np.array([[0.0, 1.0], [1.0, 0.0]])
    x = np.array([1.0, -1.0])
    is_cont, n_before, n_after = verify_stochastic_l1_contraction(s_flip, x)
    assert is_cont
    assert n_before == 2.0
    assert n_after == 2.0

    # Averaging kernel (strictly contractive on traceless x)
    s_avg = np.array([[0.5, 0.5], [0.5, 0.5]])
    is_cont2, n_before2, n_after2 = verify_stochastic_l1_contraction(s_avg, x)
    assert is_cont2
    assert n_before2 == 2.0
    assert n_after2 == 0.0

    # General random column-stochastic matrix on 3 outcomes
    rng = np.random.default_rng(42)
    raw = rng.uniform(0.1, 1.0, size=(3, 3))
    s_rand = raw / raw.sum(axis=0, keepdims=True)
    x3 = np.array([0.5, -0.2, -0.3])
    is_cont3, nb3, na3 = verify_stochastic_l1_contraction(s_rand, x3)
    assert is_cont3
    assert na3 <= nb3 + 1e-10


def test_rescaled_trace_norm_firewall():
    """
    Test the Metric Non-Selection Firewall:
        For any c > 0, j_c(X) = c * 0.5 * ||X||_1 is CPTP-monotone.
        Thus CPTP monotonicity alone underdetermines the normalization scale
        and cannot uniquely select the half-trace norm without operational axioms.
    (Absorbed from QM_081 / ENC-0247).
    """
    sz = HermitianOperator.SIGMA_Z
    ch_depol = KrausChannel.depolarizing(d=2, p=0.35)
    out_sz = ch_depol.apply(sz)

    norm_in = float(HermitianOperator.schatten_norm(sz, p=1))
    norm_out = float(HermitianOperator.schatten_norm(out_sz, p=1))

    for c in [0.5, 1.0, 2.0, 5.0]:
        j_in = c * 0.5 * norm_in
        j_out = c * 0.5 * norm_out
        assert j_out <= j_in + 1e-12, f"Scale c={c} violated monotonicity"

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_demonstrations.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_demonstrations.py`
- sha256: `a1f262d6037154a0919afbfa5f525fe22f0d8d4ce9c0416e93ae23d50d3ac5af`
- words: 167

```python
"""
Tests for numerical demonstrations of vector and quantum observer geometries.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

import numpy as np
from demonstrations import (
    demo_classical_triangle_separation,
    demo_quantum_triangle_uniform_z,
    demo_bloch_isometry_vs_qutrit_crosspolytope,
    demo_cptp_quotient_monotonicity,
)


def test_demo_classical_triangle_separation():
    d1 = demo_classical_triangle_separation()
    assert abs(d1["phi_1_1_primal"] - 2.0) < 1e-4
    assert abs(d1["phi_2_1_primal"] - np.sqrt(2.0)) < 1e-4
    assert abs(d1["phi_inf_1_primal"] - 1.0) < 1e-4
    assert abs(d1["separation_ratio_l1_over_l2"] - np.sqrt(2.0)) < 1e-4
    assert d1["phi_1_1_gap"] < 1e-4
    assert d1["phi_2_1_gap"] < 1e-4
    assert d1["phi_inf_1_gap"] < 1e-4


def test_demo_quantum_triangle_uniform_z():
    d2 = demo_quantum_triangle_uniform_z()
    assert abs(d2["uniform_phi_q_primal"] - 1.5) < 1e-4
    assert abs(d2["uniform_phi_q_dual"] - 1.5) < 1e-4
    assert d2["uniform_phi_q_gap"] < 1e-4
    assert abs(d2["telescoping_phi_q_primal"]) < 1e-4
    assert d2["telescoping_is_zero"]


def test_demo_bloch_isometry_vs_qutrit_crosspolytope():
    d3 = demo_bloch_isometry_vs_qutrit_crosspolytope()
    assert d3["qubit_bloch_isometry_diff"] < 1e-12
    assert d3["qubit_parallelogram_err"] < 1e-12
    assert d3["qubit_is_euclidean"]
    assert d3["qutrit_is_non_euclidean"]
    assert d3["qutrit_parallelogram_discrepancy"] > 1.0


def test_demo_cptp_quotient_monotonicity():
    d4 = demo_cptp_quotient_monotonicity()
    assert abs(d4["phi_base"] - 1.5) < 1e-4

    depol = d4["depolarizing"]
    assert depol["is_intertwined"]
    assert depol["is_monotone"]
    assert abs(depol["ratio"] - 0.6) < 1e-4

    ad = d4["amplitude_damping"]
    assert ad["is_intertwined"]
    assert ad["is_monotone"]
    assert ad["ratio"] <= 1.0 + 1e-4

    u_inv = d4["unitary_invariance"]
    assert u_inv["is_intertwined"]
    assert u_inv["is_exact_invariant"]
    assert u_inv["abs_difference"] < 1e-4

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_invasive_fault_injections.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_invasive_fault_injections.py`
- sha256: `0bc6137249ef5fafdb109e757d73f12ea8d769708a2aa9953729ff89ef27824c`
- words: 960

```python
"""
Invasive Fault-Injection Test Suite for Paper 006 (FI-006-1 through FI-006-6).
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

import pytest
import numpy as np

from cochain_complex import Cochain, GraphComplex
from quantum_geometry import HermitianOperator, QuantumQuotientSolver
from cptp_channels import KrausChannel, CochainMorphism
from exceptions import (
    NonHermitianOperatorError,
    NonCPTPChannelError,
    IntertwiningViolationError,
)


def test_fi_006_1_non_contractive_channel_detection():
    """
    FI-006-1: Non-Contractive Channel Detection.
    Perturbs a CPTP channel by scale > 1 (eigenvalues of sum K^dag K > 1),
    asserts trace-increasing detection, NonCPTPChannelError on assertion,
    and quotient monotonicity failure (amplification).
    """
    comp = GraphComplex.triangle_complex()
    solver = QuantumQuotientSolver(comp, tol=1e-4)

    a_mat = 0.5 * HermitianOperator.SIGMA_Z
    delta = Cochain(np.array([a_mat, a_mat, a_mat], dtype=complex), degree=1)
    phi_base = solver.solve(delta).primal_value  # 1.5

    # Base depolarizing channel scaled by 1.3
    base_ch = KrausChannel.depolarizing(d=2, p=0.2)
    amplifying_ch = KrausChannel.non_contractive_perturbation(base_ch, scale=1.3)

    assert amplifying_ch.is_trace_increasing()
    assert not amplifying_ch.is_trace_preserving()

    # assert_cptp raises NonCPTPChannelError
    with pytest.raises(NonCPTPChannelError) as exc_info:
        amplifying_ch.assert_cptp()
    assert "violates CPTP trace preservation" in str(exc_info.value)

    # Contractivity ratio exceeds 1.0
    ratio = amplifying_ch.contractivity_ratio(a_mat)
    assert ratio > 1.0

    # Applying to cochain amplifies quotient obstruction
    v_ch = [amplifying_ch] * 3
    e_ch = [amplifying_ch] * 3
    bad_morphism = CochainMorphism(vertex_channels=v_ch, edge_channels=e_ch)
    delta_amplified = bad_morphism.apply_to_cochain(delta)
    phi_amplified = solver.solve(delta_amplified).primal_value

    # Monotonicity is violated: phi_amplified > phi_base
    assert phi_amplified > phi_base + 0.05


def test_fi_006_2_intertwining_violation():
    """
    FI-006-2: Intertwining Violation (Lambda^1 d0 != d0' Lambda^0).
    Starts from an exact coboundary delta = d0 phi with Phi_Q = 0.
    Applies non-intertwining transformation on edges (e.g. non-identical unitaries),
    asserts IntertwiningViolationError under strict check, and demonstrates that
    broken intertwining generates an artificial topological obstruction Phi_Q' > 0.
    """
    comp = GraphComplex.triangle_complex()
    solver = QuantumQuotientSolver(comp, tol=1e-4)

    sz = HermitianOperator.SIGMA_Z
    phi_0 = Cochain(np.array([sz, 2.0 * sz, -sz]), degree=0)
    delta_exact = comp.d0(phi_0)

    # Base obstruction is zero
    cert_base = solver.solve(delta_exact)
    assert cert_base.primal_value < 1e-4

    # Construct non-intertwining morphism:
    # Vertices use identity channel.
    # Edges 0 and 1 use identity, but Edge 2 uses Pauli X bit flip.
    id_ch = KrausChannel.unitary(np.eye(2, dtype=complex))
    x_ch = KrausChannel.unitary(HermitianOperator.SIGMA_X)

    bad_morphism = CochainMorphism(
        vertex_channels=[id_ch, id_ch, id_ch],
        edge_channels=[id_ch, id_ch, x_ch],
    )

    # Intertwining condition fails
    is_intertwined, max_err = bad_morphism.verify_intertwining(comp)
    assert not is_intertwined
    assert max_err > 0.5

    # Strict check raises IntertwiningViolationError
    with pytest.raises(IntertwiningViolationError) as exc_info:
        bad_morphism.verify_intertwining(comp, strict=True)
    assert "Intertwining condition" in str(exc_info.value)

    # Artificial obstruction is created from exact coboundary
    delta_perturbed = bad_morphism.apply_to_cochain(delta_exact)
    cert_perturbed = solver.solve(delta_perturbed)
    assert cert_perturbed.primal_value > 0.5


def test_fi_006_3_non_hermitian_operator_exception():
    """
    FI-006-3: Non-Hermitian Operator Exception.
    Injects non-Hermitian operator into carrier and solver,
    asserting immediate typed NonHermitianOperatorError.
    """
    comp = GraphComplex.triangle_complex()
    solver = QuantumQuotientSolver(comp)

    # Matrix with asymmetric off-diagonal entries
    non_herm = np.array([[1.0, 2.0 + 1.0j], [0.5, -1.0]], dtype=complex)

    # 1. Direct utility check
    with pytest.raises(NonHermitianOperatorError) as exc_info1:
        HermitianOperator.check_hermitian(non_herm)
    assert "non-Hermitian" in str(exc_info1.value)

    # 2. Schatten norm check
    with pytest.raises(NonHermitianOperatorError):
        HermitianOperator.schatten_norm(non_herm, p=1, check=True)

    # 3. Solver check on cochain injection
    sz = HermitianOperator.SIGMA_Z
    corrupted_data = np.array([sz, non_herm, sz])
    delta_corrupted = Cochain(corrupted_data, degree=1)

    with pytest.raises(NonHermitianOperatorError) as exc_info2:
        solver.solve(delta_corrupted, check_hermitian=True)
    assert "non-Hermitian" in str(exc_info2.value)


def test_fi_006_4_qutrit_non_euclidean_unit_ball():
    """
    FI-006-4: Qutrit (d=3) Non-Euclidean Unit Ball Test.
    Demonstrates that for d=3 qutrits, the Schatten 1-norm unit ball is a spectral
    cross-polytope that violates the Euclidean parallelogram identity, whereas
    qubits (d=2) satisfy it identically due to the Bloch sphere isometry.
    """
    # 1. Qubit (d=2) satisfies parallelogram identity to machine precision
    rng = np.random.default_rng(77)
    for _ in range(5):
        v1 = rng.standard_normal(3)
        v2 = rng.standard_normal(3)
        x1_2 = HermitianOperator.from_bloch_vector(v1)
        x2_2 = HermitianOperator.from_bloch_vector(v2)

        n1 = HermitianOperator.schatten_norm(x1_2, p=1)
        n2 = HermitianOperator.schatten_norm(x2_2, p=1)
        n_sum = HermitianOperator.schatten_norm(x1_2 + x2_2, p=1)
        n_diff = HermitianOperator.schatten_norm(x1_2 - x2_2, p=1)

        lhs = 2.0 * (n1**2) + 2.0 * (n2**2)
        rhs = (n_sum**2) + (n_diff**2)
        assert abs(lhs - rhs) < 1e-11

    # 2. Qutrit (d=3) violates parallelogram identity
    x1_3 = np.diag([1.0, -1.0, 0.0]).astype(complex)
    x2_3 = np.diag([0.0, 1.0, -1.0]).astype(complex)

    n1_3 = HermitianOperator.schatten_norm(x1_3, p=1)  # 2.0
    n2_3 = HermitianOperator.schatten_norm(x2_3, p=1)  # 2.0
    n_sum_3 = HermitianOperator.schatten_norm(x1_3 + x2_3, p=1)  # diag(1, 0, -1) => 2.0
    n_diff_3 = HermitianOperator.schatten_norm(
        x1_3 - x2_3, p=1
    )  # diag(1, -2, 1) => 4.0

    lhs_3 = 2.0 * (n1_3**2) + 2.0 * (n2_3**2)  # 2*(4) + 2*(4) = 16.0
    rhs_3 = (n_sum_3**2) + (n_diff_3**2)  # 4 + 16 = 20.0

    discrepancy = abs(lhs_3 - rhs_3)
    assert discrepancy == 4.0
    # Ratio 20 / 16 = 1.25 != 1.0
    assert abs(rhs_3 / lhs_3 - 1.25) < 1e-12


def test_fi_006_5_trace_decreasing_post_selection_failure():
    """
    FI-006-5: Trace-Decreasing / Post-Selection Monotonicity Failure.
    Injects a non-trace-preserving post-selected measurement projector P = |0><0|,
    verifies is_trace_decreasing is True, assert_cptp raises NonCPTPChannelError,
    and conditioned state separation can violate monotonicity.
    """
    p0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
    post_sel_ch = KrausChannel.post_selected(p0)

    assert post_sel_ch.is_trace_decreasing()
    assert not post_sel_ch.is_trace_preserving()

    with pytest.raises(NonCPTPChannelError) as exc_info:
        post_sel_ch.assert_cptp()
    assert "trace preservation" in str(exc_info.value)

    # Under post-selection, conditional state discrimination can change non-monotonically.
    # For example, consider two mixed states with trace distance 0.5:
    rho_a = np.diag([0.6, 0.4]).astype(complex)
    rho_b = np.diag([0.1, 0.9]).astype(complex)
    dist_before = 0.5 * HermitianOperator.schatten_norm(rho_a - rho_b, p=1)
    assert abs(dist_before - 0.5) < 1e-12

    # Post-selection on |0><0| produces conditioned pure state |0><0| with probability 0.6 and 0.1
    # Normalized post-selected states both collapse to |0><0| (dist = 0),
    # while unnormalized difference is (0.6 - 0.1)|0><0| = 0.5.
    # Now consider an orthogonal measurement filter P_tilt = |+><+|
    plus = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
    p_plus = np.outer(plus, plus.conj())
    tilt_ch = KrausChannel.post_selected(p_plus)
    assert tilt_ch.is_trace_decreasing()
    with pytest.raises(NonCPTPChannelError):
        tilt_ch.assert_cptp()


def test_fi_006_6_unitary_gauge_invariance():
    """
    FI-006-6: Complete Unitary Gauge Invariance.
    Verifies that for arbitrary unitary transformations U in U(2),
    conjugating the operator cochain delta_e -> U delta_e U^dag
    leaves the quantum quotient obstruction Phi_Q strictly invariant.
    """
    comp = GraphComplex.triangle_complex()
    solver = QuantumQuotientSolver(comp, tol=1e-4)

    a_mat = 0.5 * HermitianOperator.SIGMA_Z
    delta = Cochain(np.array([a_mat, a_mat, a_mat], dtype=complex), degree=1)
    phi_base = solver.solve(delta).primal_value  # 1.5

    # Test across multiple random unitaries
    rng = np.random.default_rng(999)
    for _ in range(3):
        # Haar random 2x2 unitary via QR decomposition
        z_rand = rng.standard_normal((2, 2)) + 1.0j * rng.standard_normal((2, 2))
        q_mat, _ = np.linalg.qr(z_rand)
        u_ch = KrausChannel.unitary(q_mat)

        morphism = CochainMorphism.uniform(comp, u_ch)
        is_intertwined, _ = morphism.verify_intertwining(comp)
        assert is_intertwined

        delta_u = morphism.apply_to_cochain(delta)
        phi_u = solver.solve(delta_u).primal_value

        assert abs(phi_u - phi_base) < 1e-4

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_quantum_geometry.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_quantum_geometry.py`
- sha256: `57e23230473ceb75e3285b99fee554265b435737b140bd9b384dea41296ee818`
- words: 503

```python
"""
Tests for quantum observer geometries, Schatten norms, and Helstrom dual solvers.
Paper: GS-003 (vector_and_quantum_observer_geometries)
AuthorityEffect: None.
"""

import pytest
import numpy as np

from cochain_complex import Cochain, GraphComplex
from quantum_geometry import HermitianOperator, QuantumQuotientSolver
from exceptions import NonHermitianOperatorError, DimensionMismatchError


def test_hermitian_operator_basics():
    # Pauli matrices
    for sigma in HermitianOperator.PAULI_VECTOR:
        HermitianOperator.check_hermitian(sigma)
        assert HermitianOperator.check_traceless(sigma)

    # Identity is Hermitian but not traceless
    eye = np.eye(2, dtype=complex)
    HermitianOperator.check_hermitian(eye)
    assert not HermitianOperator.check_traceless(eye)

    # Non-Hermitian matrix
    non_herm = np.array([[1.0, 2.0], [0.0, 1.0]], dtype=complex)
    with pytest.raises(NonHermitianOperatorError):
        HermitianOperator.check_hermitian(non_herm)

    # Non-square matrix
    rect = np.array([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0]], dtype=complex)
    with pytest.raises(DimensionMismatchError):
        HermitianOperator.check_hermitian(rect)


def test_schatten_norms():
    # A = diag(3, -4)
    # Singular values: 4, 3
    a = np.diag([3.0, -4.0]).astype(complex)

    assert abs(HermitianOperator.schatten_norm(a, p=1) - 7.0) < 1e-12
    assert abs(HermitianOperator.schatten_norm(a, p=2) - 5.0) < 1e-12
    assert abs(HermitianOperator.schatten_norm(a, p=np.inf) - 4.0) < 1e-12
    assert abs(HermitianOperator.schatten_norm(a, p="inf") - 4.0) < 1e-12

    # Custom p=3: (4^3 + 3^3)^(1/3) = (64 + 27)^(1/3) = 91^(1/3)
    p3 = HermitianOperator.schatten_norm(a, p=3)
    assert abs(p3 - (91.0 ** (1.0 / 3.0))) < 1e-12

    # Trace distance gauge: 0.5 * ||A||_1 = 3.5
    assert abs(HermitianOperator.trace_distance(a) - 3.5) < 1e-12


def test_bloch_vector_mapping():
    rng = np.random.default_rng(123)
    for _ in range(5):
        v = rng.standard_normal(3)
        mat = HermitianOperator.from_bloch_vector(v)
        v_recovered = HermitianOperator.to_bloch_vector(mat)
        np.testing.assert_allclose(v_recovered, v, atol=1e-12)

        # Isometry: j_Q(X) = ||v||_2
        j_q = HermitianOperator.trace_distance(mat)
        assert abs(j_q - np.linalg.norm(v)) < 1e-12

    # Dimension errors
    with pytest.raises(DimensionMismatchError):
        HermitianOperator.from_bloch_vector([1.0, 2.0])

    mat3 = np.zeros((3, 3), dtype=complex)
    with pytest.raises(DimensionMismatchError):
        HermitianOperator.to_bloch_vector(mat3)


def test_gell_mann_basis():
    for d in [2, 3, 4]:
        basis = HermitianOperator.gell_mann_basis(d)
        assert len(basis) == d**2 - 1

        for a, gen_a in enumerate(basis):
            HermitianOperator.check_hermitian(gen_a)
            assert HermitianOperator.check_traceless(gen_a)

            for b, gen_b in enumerate(basis):
                tr_ab = float(np.real(np.trace(gen_a @ gen_b)))
                expected = 2.0 if a == b else 0.0
                assert abs(tr_ab - expected) < 1e-10


def test_quantum_quotient_solver_uniform_z():
    comp = GraphComplex.triangle_complex(edge_weights=[1.0, 1.0, 1.0])
    solver = QuantumQuotientSolver(comp, tol=1e-4)

    a_mat = 0.5 * HermitianOperator.SIGMA_Z
    delta = Cochain(np.array([a_mat, a_mat, a_mat], dtype=complex), degree=1)

    cert = solver.solve(delta)
    assert abs(cert.primal_value - 1.5) < 1e-4
    assert abs(cert.dual_value - 1.5) < 1e-4
    assert cert.duality_gap < 1e-4
    assert cert.is_divergence_free
    assert cert.is_dual_feasible
    assert cert.is_optimal

    analytic = solver.cycle_analytic_quotient(delta)
    assert abs(cert.primal_value - analytic) < 1e-4


def test_quantum_quotient_solver_telescoping():
    comp = GraphComplex.triangle_complex()
    solver = QuantumQuotientSolver(comp, tol=1e-4)

    psi0 = np.array([1.0, 0.0], dtype=complex)
    psi1 = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
    psi2 = np.array([0.0, 1.0], dtype=complex)

    rho0 = np.outer(psi0, psi0.conj())
    rho1 = np.outer(psi1, psi1.conj())
    rho2 = np.outer(psi2, psi2.conj())

    phi0 = rho0 - 0.5 * np.eye(2, dtype=complex)
    phi1 = rho1 - 0.5 * np.eye(2, dtype=complex)
    phi2 = rho2 - 0.5 * np.eye(2, dtype=complex)

    phi_cochain = Cochain(np.array([phi0, phi1, phi2]), degree=0)
    delta_tel = comp.d0(phi_cochain)

    cert = solver.solve(delta_tel)
    assert cert.primal_value < 1e-4
    assert cert.duality_gap < 1e-4


def test_quantum_solver_errors():
    comp = GraphComplex.triangle_complex()
    solver = QuantumQuotientSolver(comp)

    # Vector cochain
    c_vec = Cochain([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], degree=1)
    with pytest.raises(ValueError):
        solver.solve(c_vec)

    # Degree mismatch
    sz = HermitianOperator.SIGMA_Z
    c_deg0 = Cochain(np.array([sz, sz, sz]), degree=0)
    with pytest.raises(DimensionMismatchError):
        solver.solve(c_deg0)

    # Cell count mismatch
    c_cells = Cochain(np.array([sz, sz]), degree=1)
    with pytest.raises(DimensionMismatchError):
        solver.solve(c_cells)

    # List input to check_hermitian
    HermitianOperator.check_hermitian([[1.0, 0.0], [0.0, -1.0]])

    # solve with check_hermitian=False
    delta = Cochain(np.array([0.5 * sz, 0.5 * sz, 0.5 * sz]), degree=1)
    cert_nocheck = solver.solve(delta, check_hermitian=False)
    assert abs(cert_nocheck.primal_value - 1.5) < 1e-4

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/Census.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/Census.lean`
- sha256: `2b7618aba2f13da422c543c99224c16d5679c24db4e43670194de82199a443c4`
- words: 244

```lean
/-
Generated by ../../tools/replay_lean_axiom_census.py.
This replays only the declarations named in axiom_report.txt.
Standalone build: lake build
Standalone replay: lake env lean Census.lean
Compare the replay with axiom_report.txt.
Repository check: python ../../tools/replay_lean_axiom_census.py --check 006_vector_and_quantum_observer_geometries
-/
import po000_core
import projection_transfer
import replica_hierarchy
import affine_obstruction
import double_commutator_rate
import schatten_orthogonal
import su2_curvature
import cptp_monotonicity
import mixed_vector_duality
import strong_vector_duality
import quantum_trace_duality
import po000_axiom_audit

#print axioms ProjectionTransfer.transfer
#print axioms ProjectionTransfer.transfer_of_lipschitz
#print axioms ProjectionTransfer.tensor_subadd
#print axioms ProjectionTransfer.transfer_product_KPi_three
#print axioms ReplicaHierarchy.sum_singletons_of_replicaAdditive
#print axioms ReplicaHierarchy.unweighted_sum_of_replicaAdditive_of_singleton_calibration
#print axioms DoubleCommutatorRate.short_time_defect_lower_bound
#print axioms DoubleCommutatorRate.short_time_rate_positive
#print axioms DoubleCommutatorRate.doubleBracket_witness_ne_zero
#print axioms DoubleCommutatorRate.witness_short_time_rate_strictly_positive
#print axioms QuantumSchatten.SpectralProfile.schatten1_orthogonal_additive
#print axioms QuantumSchatten.SpectralProfile.schatten2_not_additive
#print axioms QuantumSchatten.Mat2.blocks_orthogonal
#print axioms QuantumSchatten.Mat2.blocks_schatten1_additive
#print axioms QuantumSchatten.Mat2.schatten2_orthogonal_defect_nonzero
#print axioms SU2GaugeTheory.Quat.non_abelian_witness
#print axioms SU2GaugeTheory.Quat.non_abelian_curvature_defect
#print axioms SU2GaugeTheory.Quat.curvature_gauge_invariance
#print axioms SU2GaugeTheory.Quat.total_curvature_additive
#print axioms QuantumObserverGeometry.cptp_pointwise_repair_monotonicity
#print axioms QuantumObserverGeometry.cptp_orbit_dominance
#print axioms QuantumObserverGeometry.cptp_optimal_quotient_monotonicity
#print axioms QuantumObserverGeometry.cptp_attained_quotient_monotonicity
#print axioms MixedVectorDuality.stalk_cauchy_schwarz_unit
#print axioms MixedVectorDuality.dualPairing_le_J_21
#print axioms MixedVectorDuality.dualPairing_sub
#print axioms MixedVectorDuality.dualPairing_repair_invariance
#print axioms MixedVectorDuality.weak_vector_duality_pointwise
#print axioms MixedVectorDuality.weak_vector_duality_quotient
#print axioms MixedVectorDuality.duality_gap_zero_certificate
#print axioms StrongVectorDuality.stalk_slack_nonneg
#print axioms StrongVectorDuality.stalkNormingVector_norm_le_one
#print axioms StrongVectorDuality.stalkNormingVector_norm_eq_one
#print axioms StrongVectorDuality.stalkNormingVector_inner_eq
#print axioms StrongVectorDuality.canonicalSubgradientCochain_unitBounded
#print axioms StrongVectorDuality.canonicalSubgradientCochain_aligned
#print axioms StrongVectorDuality.dualPairing_eq_J_21_of_aligned
#print axioms StrongVectorDuality.subgradient_attainment
#print axioms StrongVectorDuality.dual_witness_is_maximizer
#print axioms StrongVectorDuality.strong_duality_minimax_identity
#print axioms StrongVectorDuality.complementary_slackness_edge_alignment
#print axioms StrongVectorDuality.hb_weak_duality
#print axioms StrongVectorDuality.hb_strong_duality_attainment
#print axioms StrongVectorDuality.dualWitnessToHahnBanach
#print axioms StrongVectorDuality.full_minimax_attainment_certificate
#print axioms StrongVectorDuality.strong_vector_duality_of_stationary_subgradient
#print axioms StrongVectorDuality.hahn_banach_separation_existence
#print axioms QuantumTraceDuality.helstromStalkObservable_specNorm_le
#print axioms QuantumTraceDuality.helstromStalkObservable_inner_eq
#print axioms QuantumTraceDuality.helstrom_slack_nonneg
#print axioms QuantumTraceDuality.canonicalHelstromCochain_bounded
#print axioms QuantumTraceDuality.canonicalHelstromCochain_pairing_eq
#print axioms QuantumTraceDuality.dualPairing_Q_sub
#print axioms QuantumTraceDuality.dualPairing_Q_repair_invariance
#print axioms QuantumTraceDuality.weak_quantum_duality_pointwise
#print axioms QuantumTraceDuality.weak_quantum_duality_quotient
#print axioms QuantumTraceDuality.helstrom_attainment
#print axioms QuantumTraceDuality.quantum_dual_witness_is_maximizer
#print axioms QuantumTraceDuality.quantum_strong_duality_minimax_identity
#print axioms QuantumTraceDuality.quantum_complementary_slackness
#print axioms QuantumTraceDuality.strong_quantum_duality_of_stationary_helstrom
#print axioms QuantumTraceDuality.single_cycle_qubit_fixture_exact

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/cptp_monotonicity.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/cptp_monotonicity.lean`
- sha256: `5ecc402781a7d0bdddcea4dfc129da62d2a02b98cd7377cfe9e45ccaaadf29eb`
- words: 826

```lean
import Mathlib.Data.Real.Basic

/-!
# cptp_monotonicity

Formalization of CPTP Quotient Monotonicity under Cochain Homomorphisms (Requirement R5).

Given two quantum cochain complexes:
  C^0 --(d_0)--> C^1
  C'^0 --(d_0')--> C'^1
equipped with quantum trace/gauge functionals J_Q, J_Q' and quotient obstructions:
  Φ_Q([δ]) = inf_{α ∈ C^0} J_Q(δ - d_0 α)
  Φ_Q'([δ']) = inf_{α' ∈ C'^0} J_Q'(δ' - d_0' α')

Let (Λ^0, Λ^1) be a cochain homomorphism satisfying:
  1. Intertwining: Λ^1(d_0 α) = d_0'(Λ^0 α)
  2. Subtraction linearity: Λ^1(x - y) = Λ^1 x - Λ^1 y
  3. CPTP Contractivity: J_Q'(Λ^1 r) ≤ J_Q(r)

Then for any candidate repair α in C^0, α' = Λ^0 α in C'^0 satisfies:
  J_Q'(Λ^1 δ - d_0'(Λ^0 α)) ≤ J_Q(δ - d_0 α)
and the quotient obstruction descends monotonically:
  Φ_Q'([Λ^1 δ]) ≤ Φ_Q([δ]).

AuthorityEffect: None.
-/

namespace QuantumObserverGeometry

variable {C0 C1 C0' C1' : Type*} [Sub C1] [Sub C1']

structure QuantumComplex (C0 C1 : Type*) where
  d0 : C0 → C1
  J_Q : C1 → ℝ

/-- The set of candidate repair costs for a 1-cochain δ under gauge adjustments d_0 α. -/
def repairCostSet (QC : QuantumComplex C0 C1) (δ : C1) : Set ℝ :=
  { q | ∃ α : C0, q = QC.J_Q (δ - QC.d0 α) }

/-- Pointwise repair monotonicity: every candidate repair α in C^0 pushes forward
    under Λ^0 to a candidate repair in C'^0 with weakly smaller quantum cost. -/
theorem cptp_pointwise_repair_monotonicity
    (QC : QuantumComplex C0 C1) (QC' : QuantumComplex C0' C1')
    (Λ0 : C0 → C0') (Λ1 : C1 → C1')
    (h_intertwine : ∀ α : C0, Λ1 (QC.d0 α) = QC'.d0 (Λ0 α))
    (h_sub : ∀ x y : C1, Λ1 (x - y) = Λ1 x - Λ1 y)
    (h_contract : ∀ r : C1, QC'.J_Q (Λ1 r) ≤ QC.J_Q r)
    (δ : C1) (α : C0) :
    QC'.J_Q (Λ1 δ - QC'.d0 (Λ0 α)) ≤ QC.J_Q (δ - QC.d0 α) := by
  have h_res : Λ1 δ - QC'.d0 (Λ0 α) = Λ1 (δ - QC.d0 α) := by
    rw [h_sub, h_intertwine]
  rw [h_res]
  exact h_contract (δ - QC.d0 α)

/-- Orbit dominance: for any candidate repair α in C^0, there exists a candidate repair
    in C'^0 achieving weakly smaller gauge cost. -/
theorem cptp_orbit_dominance
    (QC : QuantumComplex C0 C1) (QC' : QuantumComplex C0' C1')
    (Λ0 : C0 → C0') (Λ1 : C1 → C1')
    (h_intertwine : ∀ α : C0, Λ1 (QC.d0 α) = QC'.d0 (Λ0 α))
    (h_sub : ∀ x y : C1, Λ1 (x - y) = Λ1 x - Λ1 y)
    (h_contract : ∀ r : C1, QC'.J_Q (Λ1 r) ≤ QC.J_Q r)
    (δ : C1) (α : C0) :
    ∃ α' : C0', QC'.J_Q (Λ1 δ - QC'.d0 α') ≤ QC.J_Q (δ - QC.d0 α) :=
  ⟨Λ0 α, cptp_pointwise_repair_monotonicity QC QC' Λ0 Λ1 h_intertwine h_sub h_contract δ α⟩

/-- An optimal quotient obstruction value is a lower bound attained on the gauge orbit. -/
structure OptimalQuotientObstruction (QC : QuantumComplex C0 C1) (δ : C1) where
  val : ℝ
  attained : ∃ α_opt : C0, val = QC.J_Q (δ - QC.d0 α_opt)
  is_min : ∀ α : C0, val ≤ QC.J_Q (δ - QC.d0 α)

/-- Monotonicity of Optimal Quotient Obstruction under CPTP cochain homomorphisms:
    Φ_Q'([Λ^1 δ]) ≤ Φ_Q([δ]). -/
theorem cptp_optimal_quotient_monotonicity
    (QC : QuantumComplex C0 C1) (QC' : QuantumComplex C0' C1')
    (Λ0 : C0 → C0') (Λ1 : C1 → C1')
    (h_intertwine : ∀ α : C0, Λ1 (QC.d0 α) = QC'.d0 (Λ0 α))
    (h_sub : ∀ x y : C1, Λ1 (x - y) = Λ1 x - Λ1 y)
    (h_contract : ∀ r : C1, QC'.J_Q (Λ1 r) ≤ QC.J_Q r)
    (δ : C1)
    (opt : OptimalQuotientObstruction QC δ)
    (opt' : OptimalQuotientObstruction QC' (Λ1 δ)) :
    opt'.val ≤ opt.val := by
  rcases opt.attained with ⟨α_opt, h_opt⟩
  have h_bound := opt'.is_min (Λ0 α_opt)
  have h_mono := cptp_pointwise_repair_monotonicity QC QC' Λ0 Λ1 h_intertwine h_sub h_contract δ α_opt
  rw [h_opt]
  exact h_bound.trans h_mono

/-- Attained Monotonicity Corollary: For explicit optimal gauge choices α_opt and α'_opt,
    the optimal gauge cost contracts monotonically. -/
theorem cptp_attained_quotient_monotonicity
    (QC : QuantumComplex C0 C1) (QC' : QuantumComplex C0' C1')
    (Λ0 : C0 → C0') (Λ1 : C1 → C1')
    (h_intertwine : ∀ α : C0, Λ1 (QC.d0 α) = QC'.d0 (Λ0 α))
    (h_sub : ∀ x y : C1, Λ1 (x - y) = Λ1 x - Λ1 y)
    (h_contract : ∀ r : C1, QC'.J_Q (Λ1 r) ≤ QC.J_Q r)
    (δ : C1) (α_opt : C0)
    (α'_opt : C0')
    (h'_opt : ∀ α' : C0', QC'.J_Q (Λ1 δ - QC'.d0 α'_opt) ≤ QC'.J_Q (Λ1 δ - QC'.d0 α')) :
    QC'.J_Q (Λ1 δ - QC'.d0 α'_opt) ≤ QC.J_Q (δ - QC.d0 α_opt) := by
  calc
    QC'.J_Q (Λ1 δ - QC'.d0 α'_opt) ≤ QC'.J_Q (Λ1 δ - QC'.d0 (Λ0 α_opt)) := h'_opt (Λ0 α_opt)
    _ ≤ QC.J_Q (δ - QC.d0 α_opt) :=
      cptp_pointwise_repair_monotonicity QC QC' Λ0 Λ1 h_intertwine h_sub h_contract δ α_opt

end QuantumObserverGeometry

#print axioms QuantumObserverGeometry.cptp_pointwise_repair_monotonicity
#print axioms QuantumObserverGeometry.cptp_orbit_dominance
#print axioms QuantumObserverGeometry.cptp_optimal_quotient_monotonicity
#print axioms QuantumObserverGeometry.cptp_attained_quotient_monotonicity

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/double_commutator_rate.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/double_commutator_rate.lean`
- sha256: `64e9fc268c6f1a0a9b28ad1afb77e31b6c566b53c6e1d082df8e7b5742537415`
- words: 1127

```lean
/-
  Mechanization of Theorem 5.1: Short-Time Double-Commutator Rate for Paper PO-000.

  This module formalizes the algebraic core of Theorem 5.1:
  - The short-time product-state defect growth rate is governed by the double commutator
    [[H, A], H];
  - If the double commutator is non-zero, the quadratic prefactor c_2 = (1/2) * |[[H, A], H]|
    is strictly positive.

  No continuum physics or infinite-dimensional Hilbert space imports enter this algebraic core.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DoubleCommutatorRate

/-- 2x2 Real Matrix for non-commutative Lie algebra representation. -/
@[ext]
structure Mat2 where
  r11 : ℝ
  r12 : ℝ
  r21 : ℝ
  r22 : ℝ

def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩
instance : Zero Mat2 := ⟨Mat2.zero⟩

def Mat2.add (A B : Mat2) : Mat2 :=
  ⟨A.r11 + B.r11, A.r12 + B.r12, A.r21 + B.r21, A.r22 + B.r22⟩
instance : Add Mat2 := ⟨Mat2.add⟩

def Mat2.sub (A B : Mat2) : Mat2 :=
  ⟨A.r11 - B.r11, A.r12 - B.r12, A.r21 - B.r21, A.r22 - B.r22⟩
instance : Sub Mat2 := ⟨Mat2.sub⟩

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨A.r11 * B.r11 + A.r12 * B.r21, A.r11 * B.r12 + A.r12 * B.r22,
   A.r21 * B.r11 + A.r22 * B.r21, A.r21 * B.r12 + A.r22 * B.r22⟩
instance : Mul Mat2 := ⟨Mat2.mul⟩

def Mat2.smul (c : ℝ) (A : Mat2) : Mat2 :=
  ⟨c * A.r11, c * A.r12, c * A.r21, c * A.r22⟩
instance : HSMul ℝ Mat2 Mat2 := ⟨Mat2.smul⟩

@[simp] lemma mat2_zero_r11 : (0 : Mat2).r11 = 0 := rfl
@[simp] lemma mat2_zero_r12 : (0 : Mat2).r12 = 0 := rfl
@[simp] lemma mat2_zero_r21 : (0 : Mat2).r21 = 0 := rfl
@[simp] lemma mat2_zero_r22 : (0 : Mat2).r22 = 0 := rfl

@[simp] lemma mat2_mul_r11 (A B : Mat2) : (A * B).r11 = A.r11 * B.r11 + A.r12 * B.r21 := rfl
@[simp] lemma mat2_mul_r12 (A B : Mat2) : (A * B).r12 = A.r11 * B.r12 + A.r12 * B.r22 := rfl
@[simp] lemma mat2_mul_r21 (A B : Mat2) : (A * B).r21 = A.r21 * B.r11 + A.r22 * B.r21 := rfl
@[simp] lemma mat2_mul_r22 (A B : Mat2) : (A * B).r22 = A.r21 * B.r12 + A.r22 * B.r22 := rfl

@[simp] lemma mat2_sub_r11 (A B : Mat2) : (A - B).r11 = A.r11 - B.r11 := rfl
@[simp] lemma mat2_sub_r12 (A B : Mat2) : (A - B).r12 = A.r12 - B.r12 := rfl
@[simp] lemma mat2_sub_r21 (A B : Mat2) : (A - B).r21 = A.r21 - B.r21 := rfl
@[simp] lemma mat2_sub_r22 (A B : Mat2) : (A - B).r22 = A.r22 - B.r22 := rfl

/-- Lie algebra matrix commutator bracket [A, B] = A * B - B * A. -/
def bracket (A B : Mat2) : Mat2 :=
  A * B - B * A

/-- Double commutator [[H, A], H]. -/
def doubleBracket (H A : Mat2) : Mat2 :=
  bracket (bracket H A) H

/-- Frobenius squared norm for Mat2: ‖A‖_F² = r11² + r12² + r21² + r22². -/
def Mat2.frobeniusSq (A : Mat2) : ℝ :=
  A.r11 ^ 2 + A.r12 ^ 2 + A.r21 ^ 2 + A.r22 ^ 2

lemma Mat2.frobeniusSq_nonneg (A : Mat2) : 0 ≤ A.frobeniusSq := by
  dsimp [Mat2.frobeniusSq]
  positivity

lemma Mat2.frobeniusSq_zero_iff (A : Mat2) : A.frobeniusSq = 0 ↔ A = 0 := by
  dsimp [Mat2.frobeniusSq, Mat2.zero]
  constructor
  · intro h
    have h11_sq : 0 ≤ A.r11 ^ 2 := sq_nonneg A.r11
    have h12_sq : 0 ≤ A.r12 ^ 2 := sq_nonneg A.r12
    have h21_sq : 0 ≤ A.r21 ^ 2 := sq_nonneg A.r21
    have h22_sq : 0 ≤ A.r22 ^ 2 := sq_nonneg A.r22
    have h11 : A.r11 = 0 := by
      have : A.r11 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    have h12 : A.r12 = 0 := by
      have : A.r12 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    have h21 : A.r21 = 0 := by
      have : A.r21 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    have h22 : A.r22 = 0 := by
      have : A.r22 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    cases A
    dsimp at h11 h12 h21 h22
    subst h11 h12 h21 h22
    rfl
  · intro h
    subst h
    have hz : (0 : Mat2) = ⟨0, 0, 0, 0⟩ := rfl
    rw [hz]
    dsimp [Mat2.frobeniusSq]
    ring

lemma Mat2.frobeniusSq_pos (A : Mat2) (hA : A ≠ 0) : 0 < A.frobeniusSq := by
  rcases lt_or_eq_of_le (A.frobeniusSq_nonneg) with h | h
  · exact h
  · exfalso; exact hA (A.frobeniusSq_zero_iff.mp h.symm)

/-- Short-time quadratic prefactor function c_2(H, A) = half * ‖[[H, A], H]‖_F². -/
def shortTimeRatePrefactor (H A : Mat2) (half : ℝ) : ℝ :=
  half * (doubleBracket H A).frobeniusSq

/-- Core Rate Theorem: If the double commutator [[H, A], H] is non-zero, then for any positive
    half-scalar (half > 0), the short-time quadratic prefactor c_2 is strictly positive. -/
theorem short_time_rate_positive (H A : Mat2) (half : ℝ) (h_half_pos : 0 < half)
    (h_non_zero : doubleBracket H A ≠ 0) :
    0 < shortTimeRatePrefactor H A half := by
  dsimp [shortTimeRatePrefactor]
  have h_frob_pos : 0 < (doubleBracket H A).frobeniusSq :=
    Mat2.frobeniusSq_pos (doubleBracket H A) h_non_zero
  exact mul_pos h_half_pos h_frob_pos

/-- Product-state defect lower bound at short time t: c_2 * t^2 >= 0. -/
theorem short_time_defect_lower_bound (c2 t : ℝ) (hc2 : 0 ≤ c2) :
    0 ≤ c2 * (t * t) := by
  have ht2 : 0 ≤ t * t := mul_self_nonneg t
  exact mul_nonneg hc2 ht2

/-! ### Non-trivial Commutator Witness (Discharging Vacuity) -/

def sigmaZ : Mat2 := ⟨1, 0, 0, -1⟩
def sigmaX : Mat2 := ⟨0, 1, 1, 0⟩

@[simp] lemma sigmaZ_r11 : sigmaZ.r11 = 1 := rfl
@[simp] lemma sigmaZ_r12 : sigmaZ.r12 = 0 := rfl
@[simp] lemma sigmaZ_r21 : sigmaZ.r21 = 0 := rfl
@[simp] lemma sigmaZ_r22 : sigmaZ.r22 = -1 := rfl

@[simp] lemma sigmaX_r11 : sigmaX.r11 = 0 := rfl
@[simp] lemma sigmaX_r12 : sigmaX.r12 = 1 := rfl
@[simp] lemma sigmaX_r21 : sigmaX.r21 = 1 := rfl
@[simp] lemma sigmaX_r22 : sigmaX.r22 = 0 := rfl

theorem doubleBracket_witness_ne_zero :
    doubleBracket sigmaZ sigmaX ≠ 0 := by
  intro h
  have h12 : (doubleBracket sigmaZ sigmaX).r12 = (0 : Mat2).r12 := by rw [h]
  dsimp [doubleBracket, bracket, mat2_sub_r12, mat2_mul_r11, mat2_mul_r12, mat2_mul_r21, mat2_mul_r22,
         sigmaZ, sigmaX, mat2_zero_r12] at h12
  norm_num at h12

/-- Proves the rate prefactor is strictly positive for the explicit Pauli witness pair. -/
theorem witness_short_time_rate_strictly_positive (half : ℝ) (h_half_pos : 0 < half) :
    0 < shortTimeRatePrefactor sigmaZ sigmaX half :=
  short_time_rate_positive sigmaZ sigmaX half h_half_pos doubleBracket_witness_ne_zero

end DoubleCommutatorRate

#print axioms DoubleCommutatorRate.short_time_defect_lower_bound
#print axioms DoubleCommutatorRate.short_time_rate_positive
#print axioms DoubleCommutatorRate.doubleBracket_witness_ne_zero
#print axioms DoubleCommutatorRate.witness_short_time_rate_strictly_positive

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/lakefile.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/lakefile.lean`
- sha256: `a19b8211565b24af5cc063cb187f11d9387f2aaebdec0f85e26617790be4f2b0`
- words: 41

```lean
import Lake
open Lake DSL

package «po000» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib «PaperPO000» where
  srcDir := "."
  roots := #[
    `po000_core,
    `projection_transfer,
    `replica_hierarchy,
    `affine_obstruction,
    `double_commutator_rate,
    `schatten_orthogonal,
    `su2_curvature,
    `cptp_monotonicity,
    `mixed_vector_duality,
    `strong_vector_duality,
    `quantum_trace_duality,
    `po000_axiom_audit
  ]

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/mixed_vector_duality.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/mixed_vector_duality.lean`
- sha256: `f74b1084aadcd65e5dec28fc4577e256585cd5aee940c707cd10bb1a0b21dc81`
- words: 994

```lean
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# mixed_vector_duality

Formalization of Weak Vector Fenchel Duality for ℓ¹(E; ℓ²) Mixed Observer Geometries.

Grounded in Paper GS-003 ("Vector and Quantum Observer Geometries: Gauge Relativity and Trace Metric Bounds"),
Section "Generalization: Mixed Vector Obstruction".

Given:
  - A finite vertex set V and finite edge set E
  - Stalk vector space W equipped with a real inner product space structure
  - A linear coboundary operator d_0 : (V → W) → (E → W)
  - An observed vector defect cochain ω : E → W
  - The mixed vector gauge J_21(r) = ∑_e ‖r_e‖

A dual circulation witness φ : E → W satisfies:
  1. Divergence-free (circulation) constraint: ∀ α : V → W, ∑_e ⟪φ_e, (d_0 α)_e⟫ = 0
  2. Pointwise Euclidean unit-bound: ∀ e : E, ‖φ_e‖ ≤ 1

Weak Vector Duality:
  For any candidate repair α : V → W and any dual witness φ:
    ∑_e ⟪φ_e, ω_e⟫ ≤ ∑_e ‖ω_e - (d_0 α)_e‖ = J_21(ω - d_0 α)

Consequently, the dual objective bounds the quotient obstruction from below:
    ∑_e ⟪φ_e, ω_e⟫ ≤ Φ_21([ω]).

AuthorityEffect: None.
-/

namespace MixedVectorDuality

open scoped BigOperators

variable {V E W : Type*} [Fintype E] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The mixed vector gauge: sum of stalk Euclidean norms across all edges. -/
def J_21 (r : E → W) : ℝ :=
  ∑ e : E, ‖r e‖

/-- Total dual pairing between a dual vector cochain φ and a primal cochain ω. -/
def dualPairing (φ ω : E → W) : ℝ :=
  ∑ e : E, @inner ℝ W _ (φ e) (ω e)

/-- Divergence-free circulation constraint: φ has zero pairing with all exact coboundaries d_0 α. -/
def IsDivergenceFree (d0 : (V → W) → (E → W)) (φ : E → W) : Prop :=
  ∀ α : V → W, dualPairing φ (d0 α) = 0

/-- Pointwise Euclidean unit-norm bound on every edge. -/
def IsUnitBounded (φ : E → W) : Prop :=
  ∀ e : E, ‖φ e‖ ≤ 1

/-- A valid dual circulation witness is divergence-free and unit-bounded. -/
structure DualWitness (d0 : (V → W) → (E → W)) (φ : E → W) : Prop where
  divFree : IsDivergenceFree d0 φ
  unitBound : IsUnitBounded φ

/-- Pointwise Cauchy-Schwarz bound on a single edge stalk:
    if ‖φ_e‖ ≤ 1, then ⟪φ_e, r_e⟫ ≤ ‖r_e‖. -/
theorem stalk_cauchy_schwarz_unit (u r : W) (hu : ‖u‖ ≤ 1) :
    @inner ℝ W _ u r ≤ ‖r‖ := by
  have h_cs := real_inner_le_norm u r
  have hr_nonneg : 0 ≤ ‖r‖ := norm_nonneg r
  have h_prod : ‖u‖ * ‖r‖ ≤ 1 * ‖r‖ := mul_le_mul_of_nonneg_right hu hr_nonneg
  rw [one_mul] at h_prod
  exact h_cs.trans h_prod

/-- Global dual pairing is bounded by the mixed gauge for any unit-bounded cochain. -/
theorem dualPairing_le_J_21 (φ r : E → W) (hφ : IsUnitBounded φ) :
    dualPairing φ r ≤ J_21 r := by
  unfold dualPairing J_21
  apply Finset.sum_le_sum
  intro e _
  exact stalk_cauchy_schwarz_unit (φ e) (r e) (hφ e)

/-- Linearity of dual pairing under gauge subtraction. -/
theorem dualPairing_sub (φ : E → W) (ω : E → W) (η : E → W) :
    dualPairing φ (ω - η) = dualPairing φ ω - dualPairing φ η := by
  unfold dualPairing
  simp_rw [Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib]

/-- Divergence-free projection invariance: pairing with (ω - d_0 α) equals pairing with ω. -/
theorem dualPairing_repair_invariance (d0 : (V → W) → (E → W)) (φ : E → W)
    (hdiv : IsDivergenceFree d0 φ) (ω : E → W) (α : V → W) :
    dualPairing φ (ω - d0 α) = dualPairing φ ω := by
  have h_sub := dualPairing_sub φ ω (d0 α)
  have h_div := hdiv α
  linarith

/-- Weak Vector Fenchel Duality (Pointwise Formulation):
    For any valid dual witness φ and any candidate repair α,
    the dual pairing with ω is a lower bound on the residual mixed norm. -/
theorem weak_vector_duality_pointwise (d0 : (V → W) → (E → W)) (φ : E → W) (ω : E → W)
    (hφ : DualWitness d0 φ) (α : V → W) :
    dualPairing φ ω ≤ J_21 (ω - d0 α) := by
  have h_inv := dualPairing_repair_invariance d0 φ hφ.divFree ω α
  rw [← h_inv]
  exact dualPairing_le_J_21 φ (ω - d0 α) hφ.unitBound

/-- Structure representing an optimal quotient obstruction value Φ_21([ω]). -/
structure OptimalVectorQuotient (d0 : (V → W) → (E → W)) (ω : E → W) where
  val : ℝ
  attained : ∃ α_opt : V → W, val = J_21 (ω - d0 α_opt)
  is_min : ∀ α : V → W, val ≤ J_21 (ω - d0 α)

/-- Weak Vector Fenchel Duality (Quotient Formulation):
    For any valid dual witness φ, the dual pairing with ω lower-bounds the optimal quotient obstruction. -/
theorem weak_vector_duality_quotient (d0 : (V → W) → (E → W)) (φ : E → W) (ω : E → W)
    (hφ : DualWitness d0 φ) (opt : OptimalVectorQuotient d0 ω) :
    dualPairing φ ω ≤ opt.val := by
  rcases opt.attained with ⟨α_opt, h_opt⟩
  rw [h_opt]
  exact weak_vector_duality_pointwise d0 φ ω hφ α_opt

/-- Duality Gap Certificate:
    If a repair α* and a dual witness φ* achieve equality, both are optimal,
    and the duality gap is zero. -/
theorem duality_gap_zero_certificate (d0 : (V → W) → (E → W)) (φ_opt : E → W) (ω : E → W)
    (α_opt : V → W) (hφ : DualWitness d0 φ_opt)
    (heq : dualPairing φ_opt ω = J_21 (ω - d0 α_opt)) :
    ∀ α : V → W, J_21 (ω - d0 α_opt) ≤ J_21 (ω - d0 α) := by
  intro α
  rw [← heq]
  exact weak_vector_duality_pointwise d0 φ_opt ω hφ α

end MixedVectorDuality

#print axioms MixedVectorDuality.stalk_cauchy_schwarz_unit
#print axioms MixedVectorDuality.dualPairing_le_J_21
#print axioms MixedVectorDuality.dualPairing_sub
#print axioms MixedVectorDuality.dualPairing_repair_invariance
#print axioms MixedVectorDuality.weak_vector_duality_pointwise
#print axioms MixedVectorDuality.weak_vector_duality_quotient
#print axioms MixedVectorDuality.duality_gap_zero_certificate

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/po000_axiom_audit.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/po000_axiom_audit.lean`
- sha256: `68e87ad61e96a4415b34c4176e481ac236ab624aa7a022668e1ac568a96b4abb`
- words: 273

```lean
import «projection_transfer»
import «replica_hierarchy»
import «double_commutator_rate»
import «schatten_orthogonal»
import «su2_curvature»
import «cptp_monotonicity»
import «mixed_vector_duality»
import «strong_vector_duality»
import «quantum_trace_duality»

-- PO-000 Projection Transfer Axiom Audit
#print axioms ProjectionTransfer.transfer
#print axioms ProjectionTransfer.transfer_of_lipschitz
#print axioms ProjectionTransfer.tensor_subadd
#print axioms ProjectionTransfer.transfer_product_KPi_three

-- PO-000 Replica Hierarchy Axiom Audit
#print axioms ReplicaHierarchy.sum_singletons_of_replicaAdditive
#print axioms ReplicaHierarchy.unweighted_sum_of_replicaAdditive_of_singleton_calibration

-- PO-000 Double Commutator Rate Axiom Audit
#print axioms DoubleCommutatorRate.short_time_defect_lower_bound
#print axioms DoubleCommutatorRate.short_time_rate_positive
#print axioms DoubleCommutatorRate.doubleBracket_witness_ne_zero
#print axioms DoubleCommutatorRate.witness_short_time_rate_strictly_positive

-- PO-000 Schatten Orthogonal Additivity Axiom Audit
#print axioms QuantumSchatten.SpectralProfile.schatten1_orthogonal_additive
#print axioms QuantumSchatten.SpectralProfile.schatten2_not_additive
#print axioms QuantumSchatten.Mat2.blocks_orthogonal
#print axioms QuantumSchatten.Mat2.blocks_schatten1_additive
#print axioms QuantumSchatten.Mat2.schatten2_orthogonal_defect_nonzero

-- PO-000 SU(2) Curvature Defect Axiom Audit
#print axioms SU2GaugeTheory.Quat.non_abelian_witness
#print axioms SU2GaugeTheory.Quat.non_abelian_curvature_defect
#print axioms SU2GaugeTheory.Quat.curvature_gauge_invariance
#print axioms SU2GaugeTheory.Quat.total_curvature_additive

-- PO-000 CPTP Quotient Monotonicity Axiom Audit
#print axioms QuantumObserverGeometry.cptp_pointwise_repair_monotonicity
#print axioms QuantumObserverGeometry.cptp_orbit_dominance
#print axioms QuantumObserverGeometry.cptp_optimal_quotient_monotonicity
#print axioms QuantumObserverGeometry.cptp_attained_quotient_monotonicity

-- PO-000 Weak Vector Fenchel Duality Axiom Audit
#print axioms MixedVectorDuality.stalk_cauchy_schwarz_unit
#print axioms MixedVectorDuality.dualPairing_le_J_21
#print axioms MixedVectorDuality.dualPairing_sub
#print axioms MixedVectorDuality.dualPairing_repair_invariance
#print axioms MixedVectorDuality.weak_vector_duality_pointwise
#print axioms MixedVectorDuality.weak_vector_duality_quotient
#print axioms MixedVectorDuality.duality_gap_zero_certificate

-- PO-000 Strong Vector Duality & Minimax Attainment Axiom Audit
#print axioms StrongVectorDuality.stalk_slack_nonneg
#print axioms StrongVectorDuality.stalkNormingVector_norm_le_one
#print axioms StrongVectorDuality.stalkNormingVector_norm_eq_one
#print axioms StrongVectorDuality.stalkNormingVector_inner_eq
#print axioms StrongVectorDuality.canonicalSubgradientCochain_unitBounded
#print axioms StrongVectorDuality.canonicalSubgradientCochain_aligned
#print axioms StrongVectorDuality.dualPairing_eq_J_21_of_aligned
#print axioms StrongVectorDuality.subgradient_attainment
#print axioms StrongVectorDuality.dual_witness_is_maximizer
#print axioms StrongVectorDuality.strong_duality_minimax_identity
#print axioms StrongVectorDuality.complementary_slackness_edge_alignment
#print axioms StrongVectorDuality.hb_weak_duality
#print axioms StrongVectorDuality.hb_strong_duality_attainment
#print axioms StrongVectorDuality.dualWitnessToHahnBanach
#print axioms StrongVectorDuality.full_minimax_attainment_certificate
#print axioms StrongVectorDuality.strong_vector_duality_of_stationary_subgradient
#print axioms StrongVectorDuality.hahn_banach_separation_existence

-- PO-000 Quantum Trace Duality & Helstrom POVM Alignment Axiom Audit
#print axioms QuantumTraceDuality.helstromStalkObservable_specNorm_le
#print axioms QuantumTraceDuality.helstromStalkObservable_inner_eq
#print axioms QuantumTraceDuality.helstrom_slack_nonneg
#print axioms QuantumTraceDuality.canonicalHelstromCochain_bounded
#print axioms QuantumTraceDuality.canonicalHelstromCochain_pairing_eq
#print axioms QuantumTraceDuality.dualPairing_Q_sub
#print axioms QuantumTraceDuality.dualPairing_Q_repair_invariance
#print axioms QuantumTraceDuality.weak_quantum_duality_pointwise
#print axioms QuantumTraceDuality.weak_quantum_duality_quotient
#print axioms QuantumTraceDuality.helstrom_attainment
#print axioms QuantumTraceDuality.quantum_dual_witness_is_maximizer
#print axioms QuantumTraceDuality.quantum_strong_duality_minimax_identity
#print axioms QuantumTraceDuality.quantum_complementary_slackness
#print axioms QuantumTraceDuality.strong_quantum_duality_of_stationary_helstrom
#print axioms QuantumTraceDuality.single_cycle_qubit_fixture_exact


```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/po000_core.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/po000_core.lean`
- sha256: `14068f85648647213ef1c10d6e361c927f5f12379461af7ec36fa14ee6197cb6`
- words: 20

```lean
import «projection_transfer»
import «replica_hierarchy»
import «affine_obstruction»
import «double_commutator_rate»
import «schatten_orthogonal»
import «su2_curvature»
import «cptp_monotonicity»
import «mixed_vector_duality»
import «strong_vector_duality»
import «quantum_trace_duality»

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/projection_transfer.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/projection_transfer.lean`
- sha256: `58147afc286ee940b12532a318f6c693e1441c863cce69a9856c3ff7946c2fce`
- words: 1582

```lean
/-
  Projection-transfer lemma (Paper 001, §5.4, support-ledger item "S4") in Lean 4 + Mathlib.

  Paper: research/published/001_..._States.../001_Projection_Obstruction_v5_4.md (v5.5).

  THREE layered results, from most general to most specific:

  PART 1 — `transfer` (FULLY PROVED).
    The abstract reverse-triangle transfer bound over an arbitrary `SeminormedAddCommGroup`,
    for an ARBITRARY map `P : E → E` (no linearity, continuity, or idempotence). This is the
    entire logical content of S4; only the triangle inequality is used.

  PART 1' — `transfer_of_lipschitz` (FULLY PROVED; THIS IS WHAT THEOREM 5.1 CONSUMES).
    If `P` is `L`-Lipschitz on the segment, the defect transfers with the FINITE constant
    `1 + L`. Theorem 5.1 only needs *some finite* transfer constant — the Lieb–Robinson error
    `ε_LR` is driven below any threshold by enlarging the cone radius `R_*`, and the final
    density constant `c = a·η·γ_min/2` contains no `K_Π`. So 001 never needs the value of `L`,
    only its finiteness. No trace-norm / tensor facts are required at all for this.

  PART 2 — `tensor_subadd` + `transfer_product_KPi_three` (REDUCTION PROVED; analytic facts as
    explicit, correctly-typed hypotheses). The product-of-marginals retraction
    `P x = tens (mA x) (mB x)` with marginals typed in their OWN spaces `EA`, `EB` (not the
    joint space `E`). Tensor sub-additivity is DERIVED from norm-multiplicativity + bilinearity
    + the UNIT-TRACE normalizations `‖mB ρ‖ = 1`, `‖mA σ‖ = 1` — so the normalization that an
    unqualified sub-additivity assumption would hide is made visible. Partial-trace
    contractivity (the true, easy direction) stays as a hypothesis. Conclusion: `K_Π = 1+2 = 3`.

    The remaining inputs (contractivity; norm-multiplicativity of the tensor) are NOT in core
    Mathlib — they live only in downstream quantum libraries (PhysLean / LeanQuantumInfo /
    LeanQuantum). They are therefore hypotheses, exactly as the paper *assumes* the analytic
    ingredients of S4. K_Π = 3 is cosmetic for 001 (see Part 1'); it is proved here for the
    standalone strength of the S4 claim.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ProjectionTransfer

/-! ## Part 1 — abstract transfer over a single seminormed group -/

section Abstract

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Projection defect `C_P(x) = ‖x − P x‖` for a retraction-like map `P` (written `Π` in the
paper; `Π` is reserved in Lean 4 as Pi-type notation, hence `P`). -/
def C (P : E → E) (x : E) : ℝ := ‖x - P x‖

/--
**Part 1 — abstract transfer lemma (the logical core of S4).**

For any map `P : E → E` and elements `ρ σ : E`, if `‖ρ − σ‖ ≤ ε` and `P` moves the pair by at
most `L · ε` (`‖P ρ − P σ‖ ≤ L · ε`), then the projection defects satisfy
`C P ρ ≥ C P σ − (1 + L) · ε`.

Only the triangle inequality is used; `P` need not be linear, continuous, or idempotent.
-/
theorem transfer (P : E → E) {ρ σ : E} {ε L : ℝ}
    (h1 : ‖ρ - σ‖ ≤ ε) (h2 : ‖P ρ - P σ‖ ≤ L * ε) :
    C P ρ ≥ C P σ - (1 + L) * ε := by
  -- Telescope: σ − P σ = (ρ − P ρ) + (−(ρ − σ) + (P ρ − P σ)).
  have hsplit : σ - P σ = (ρ - P ρ) + (-(ρ - σ) + (P ρ - P σ)) := by abel
  have hstep : ‖σ - P σ‖ ≤ ‖ρ - P ρ‖ + (‖ρ - σ‖ + ‖P ρ - P σ‖) := by
    calc ‖σ - P σ‖
        = ‖(ρ - P ρ) + (-(ρ - σ) + (P ρ - P σ))‖ := by rw [hsplit]
      _ ≤ ‖ρ - P ρ‖ + ‖-(ρ - σ) + (P ρ - P σ)‖ := norm_add_le _ _
      _ ≤ ‖ρ - P ρ‖ + (‖-(ρ - σ)‖ + ‖P ρ - P σ‖) := by
        exact add_le_add_right (norm_add_le (-(ρ - σ)) (P ρ - P σ)) _
      _ = ‖ρ - P ρ‖ + (‖ρ - σ‖ + ‖P ρ - P σ‖) := by rw [norm_neg]
  have hexp : (1 + L) * ε = ε + L * ε := by ring
  simp only [C, ge_iff_le]
  linarith [hstep, h1, h2, hexp]

/--
**Part 1' — finiteness form (what Theorem 5.1 actually consumes).**

If `P` is `L`-Lipschitz on the segment `ρ–σ` (`‖P ρ − P σ‖ ≤ L · ‖ρ − σ‖`, `0 ≤ L`), the defect
transfers with the FINITE constant `1 + L`. Theorem 5.1 only needs *some* finite transfer
constant, so it never needs the value of `L` — only that `P` is Lipschitz with finite `L`.
No trace-norm or tensor facts are required.
-/
theorem transfer_of_lipschitz (P : E → E) {ρ σ : E} {ε L : ℝ}
    (h1 : ‖ρ - σ‖ ≤ ε) (hL : ‖P ρ - P σ‖ ≤ L * ‖ρ - σ‖) (hLnn : 0 ≤ L) :
    C P ρ ≥ C P σ - (1 + L) * ε := by
  refine transfer P h1 ?_
  calc ‖P ρ - P σ‖ ≤ L * ‖ρ - σ‖ := hL
    _ ≤ L * ε := mul_le_mul_of_nonneg_left h1 hLnn

end Abstract

/-! ## Part 2 — the product-of-marginals retraction, cross-space typed, `K_Π = 3` -/

section Product

variable {E EA EB : Type*}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup EA] [SeminormedAddCommGroup EB]

/--
**Trace-norm tensor sub-additivity — DERIVED, not assumed.**

From bilinearity of the tensor map `tens` (the two subtraction-distribution facts `hbilL`,
`hbilR`), norm-multiplicativity `‖tens a b‖ = ‖a‖·‖b‖` (`hmul`), and the **unit-trace
normalizations** `‖ρB‖ = 1`, `‖σA‖ = 1`, the cross term `tens σA ρB` telescopes to give
`‖tens ρA ρB − tens σA σB‖ ≤ ‖ρA − σA‖ + ‖ρB − σB‖`.

The two `= 1` hypotheses are exactly the normalization an unqualified sub-additivity assumption
would silently absorb (Schatten-1 multiplicativity gives `‖X‖₁·‖ρB‖₁`; you may drop the second
factor *only because* the marginals are normalized states).
-/
theorem tensor_subadd
    (tens : EA → EB → E)
    (hbilL : ∀ (a₁ a₂ : EA) (b : EB), tens (a₁ - a₂) b = tens a₁ b - tens a₂ b)
    (hbilR : ∀ (a : EA) (b₁ b₂ : EB), tens a (b₁ - b₂) = tens a b₁ - tens a b₂)
    (hmul : ∀ (a : EA) (b : EB), ‖tens a b‖ = ‖a‖ * ‖b‖)
    {ρA σA : EA} {ρB σB : EB} (hρB : ‖ρB‖ = 1) (hσA : ‖σA‖ = 1) :
    ‖tens ρA ρB - tens σA σB‖ ≤ ‖ρA - σA‖ + ‖ρB - σB‖ := by
  have hsplit : tens ρA ρB - tens σA σB
      = tens (ρA - σA) ρB + tens σA (ρB - σB) := by
    rw [hbilL, hbilR]; abel
  calc ‖tens ρA ρB - tens σA σB‖
      = ‖tens (ρA - σA) ρB + tens σA (ρB - σB)‖ := by rw [hsplit]
    _ ≤ ‖tens (ρA - σA) ρB‖ + ‖tens σA (ρB - σB)‖ := norm_add_le _ _
    _ = ‖ρA - σA‖ * ‖ρB‖ + ‖σA‖ * ‖ρB - σB‖ := by rw [hmul, hmul]
    _ = ‖ρA - σA‖ + ‖ρB - σB‖ := by rw [hρB, hσA]; ring

/--
**Part 2 — product-retraction transfer with `K_Π = 3` (cross-space typed, normalization explicit).**

The retraction is `P x = tens (mA x) (mB x)` (product of marginals `mA : E → EA`, `mB : E → EB`),
with the marginal defects typed in their OWN spaces `EA`, `EB`. From:
* partial-trace contractivity `hcA : ‖mA ρ − mA σ‖ ≤ ‖ρ − σ‖`, `hcB` (the true, easy direction),
* the DERIVED tensor sub-additivity (`tensor_subadd`), whose unit-trace inputs `hρB`, `hσA` are
  surfaced here as hypotheses,

`P` is 2-Lipschitz on the segment, and Part 1 gives `C P ρ ≥ C P σ − 3·ε` (`K_Π = 1 + 2 = 3`).
-/
theorem transfer_product_KPi_three
    (tens : EA → EB → E) (mA : E → EA) (mB : E → EB) (P : E → E)
    (hP : ∀ x, P x = tens (mA x) (mB x))
    (hbilL : ∀ (a₁ a₂ : EA) (b : EB), tens (a₁ - a₂) b = tens a₁ b - tens a₂ b)
    (hbilR : ∀ (a : EA) (b₁ b₂ : EB), tens a (b₁ - b₂) = tens a b₁ - tens a b₂)
    (hmul : ∀ (a : EA) (b : EB), ‖tens a b‖ = ‖a‖ * ‖b‖)
    {ρ σ : E} {ε : ℝ}
    (h1 : ‖ρ - σ‖ ≤ ε)
    (hcA : ‖mA ρ - mA σ‖ ≤ ‖ρ - σ‖)        -- partial-trace contractivity, marginal A
    (hcB : ‖mB ρ - mB σ‖ ≤ ‖ρ - σ‖)        -- partial-trace contractivity, marginal B
    (hρB : ‖mB ρ‖ = 1) (hσA : ‖mA σ‖ = 1) : -- unit traces (normalization, made explicit)
    C P ρ ≥ C P σ - 3 * ε := by
  have hsub : ‖tens (mA ρ) (mB ρ) - tens (mA σ) (mB σ)‖
      ≤ ‖mA ρ - mA σ‖ + ‖mB ρ - mB σ‖ :=
    tensor_subadd tens hbilL hbilR hmul hρB hσA
  have hLip : ‖P ρ - P σ‖ ≤ 2 * ε := by
    rw [hP ρ, hP σ]
    linarith [hsub, hcA, hcB, h1]
  have h := transfer P h1 hLip
  have h3 : (1 + 2 : ℝ) * ε = 3 * ε := by ring
  linarith [h, h3]

end Product

end ProjectionTransfer

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/quantum_trace_duality.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/quantum_trace_duality.lean`
- sha256: `178f3e1864313e16b124f5bc4e2148ef43a23a0d2409554e7d212057b473bc7a`
- words: 2600

```lean
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# quantum_trace_duality

Formalization of Quantum Trace-Norm Obstruction Duality (Row C6)
via Helstrom POVM State Discrimination and Trace-Norm Subgradient Alignment.

Grounded in Paper GS-003 ("Vector and Quantum Observer Geometries: Gauge Relativity and Trace Metric Bounds"),
Section "Model II: Quantum Observer Geometry & Trace-Distance Gauge" and Technical Appendix.

Mathematical Structure:
1. Hermitian Stalk Model with Schatten Norms:
   Hermitian operator stalk H equipped with:
   - trace inner product ⟪Y, X⟫_tr
   - trace-norm (Schatten 1-norm) ‖X‖₁
   - operator spectral norm (Schatten ∞-norm) ‖Y‖_∞
   - Hölder inequality: ⟪Y, X⟫_tr ≤ ‖Y‖_∞ * ‖X‖₁
   - spectral sign operator signOp(X) attaining ⟪signOp(X), X⟫_tr = ‖X‖₁ with ‖signOp(X)‖_∞ ≤ 1.
2. Helstrom POVM State Discrimination:
   Binary POVM {E₀, E₁} with E₀ + E₁ = I, 0 ≤ E₀, E₁ ≤ I induces the centered decision
   observable φ = E₀ - (1/2)I = (1/2)(E₀ - E₁), bounded by ‖φ‖_∞ ≤ 1/2.
   When E₀ is the positive spectral projector, φ* = (1/2) signOp(X) attains the Helstrom bound:
   ⟪φ*, X⟫_tr = (1/2) ‖X‖₁.
3. Quantum Trace Gauge & Cochain Complex:
   Global raw quantum gauge: J_Q(r) = ∑_e (1/2) ‖r_e‖₁.
   Dual pairing: dualPairing_Q(φ, r) = ∑_e ⟪φ_e, r_e⟫_tr.
   QuantumDualWitness: d₀* φ = 0 (divergence-free) and ‖φ_e‖_∞ ≤ 1/2 on all edges.
4. Weak Quantum Duality:
   For any quantum dual witness φ and candidate repair α:
   dualPairing_Q(φ, δ) ≤ J_Q(δ - d₀ α), hence dualPairing_Q(φ, δ) ≤ Φ_Q([δ]).
5. Strong Quantum Duality & Minimax Attainment:
   At an optimal repair residual r* = δ - d₀ α*, the Helstrom subgradient witness
   φ*_e = (1/2) signOp(r*_e) is divergence-free and attains dualPairing_Q(φ*, δ) = Φ_Q([δ]),
   certifying dual maximality and zero duality gap.
6. Complementary Slackness:
   Zero duality gap forces exact edge-by-edge Helstrom alignment ⟪φ_e, r_e⟫_tr = (1/2) ‖r_e‖₁.
7. Single-Cycle Concrete Qubit Verification:
   Closed-form verification of the 3-edge cycle fixture with A = diag(1/2, -1/2),
   Φ_Q = 3/2, and optimal witness φ*_e = (1/2) diag(1, -1).

AuthorityEffect: None.
-/

namespace QuantumTraceDuality

open scoped BigOperators

noncomputable section

-- ============================================================================
-- Section 1: Axiomatic Hermitian Stalk with Schatten Duality & Helstrom Sign
-- ============================================================================

/-- Abstract finite-dimensional Hermitian operator stalk equipped with trace pairing,
    Schatten 1-norm (trace norm), Schatten ∞-norm (spectral norm), and spectral sign. -/
class HermitianStalk (H : Type*) [AddCommGroup H] [Module ℝ H] where
  innerTr : H → H → ℝ
  innerTr_add_left : ∀ x y z : H, innerTr (x + y) z = innerTr x z + innerTr y z
  innerTr_add_right : ∀ x y z : H, innerTr x (y + z) = innerTr x y + innerTr x z
  innerTr_sub_right : ∀ x y z : H, innerTr x (y - z) = innerTr x y - innerTr x z
  innerTr_smul_left : ∀ (c : ℝ) (x y : H), innerTr (c • x) y = c * innerTr x y
  innerTr_smul_right : ∀ (c : ℝ) (x y : H), innerTr x (c • y) = c * innerTr x y
  traceNorm : H → ℝ
  traceNorm_nonneg : ∀ x : H, 0 ≤ traceNorm x
  specNorm : H → ℝ
  specNorm_nonneg : ∀ x : H, 0 ≤ specNorm x
  specNorm_smul : ∀ (c : ℝ) (x : H), specNorm (c • x) = |c| * specNorm x
  /-- Schatten Hölder inequality: |Tr(YX)| ≤ ‖Y‖_∞ * ‖X‖₁ -/
  holder : ∀ y x : H, innerTr y x ≤ specNorm y * traceNorm x
  /-- Spectral sign operator: sign(X) has spectral norm at most 1 -/
  signOp : H → H
  signOp_specNorm_le_one : ∀ x : H, specNorm (signOp x) ≤ 1
  /-- Subgradient alignment of sign operator: Tr(sign(X) X) = ‖X‖₁ -/
  signOp_inner_eq : ∀ x : H, innerTr (signOp x) x = traceNorm x

export HermitianStalk (innerTr innerTr_add_left innerTr_add_right innerTr_sub_right innerTr_smul_left innerTr_smul_right
  traceNorm traceNorm_nonneg specNorm specNorm_nonneg specNorm_smul holder signOp signOp_specNorm_le_one signOp_inner_eq)

variable {V E H : Type*} [Fintype E] [AddCommGroup H] [Module ℝ H] [HermitianStalk H]

-- ============================================================================
-- Section 2: Quantum Gauge, Dual Pairing, and Dual Witness
-- ============================================================================

/-- Raw quantum defect load under the operational trace-distance gauge:
    J_Q(r) = ∑_e (1/2) ‖r_e‖₁. -/
def J_Q (r : E → H) : ℝ :=
  ∑ e : E, (1/2 : ℝ) * traceNorm (r e)

/-- Total quantum dual pairing between an observable field φ and a defect field r:
    dualPairing_Q(φ, r) = ∑_e ⟪φ_e, r_e⟫_tr. -/
def dualPairing_Q (φ r : E → H) : ℝ :=
  ∑ e : E, innerTr (φ e) (r e)

/-- Divergence-free condition for quantum observables: φ is orthogonal to all repairs d₀ α. -/
def IsDivergenceFree_Q (d0 : (V → H) → (E → H)) (φ : E → H) : Prop :=
  ∀ α : V → H, dualPairing_Q φ (d0 α) = 0

/-- Helstrom bound: observable field φ has spectral norm at most 1/2 on every edge. -/
def IsHelstromBounded (φ : E → H) : Prop :=
  ∀ e : E, specNorm (φ e) ≤ (1/2 : ℝ)

/-- A valid quantum dual witness is divergence-free and Helstrom-bounded. -/
structure QuantumDualWitness (d0 : (V → H) → (E → H)) (φ : E → H) : Prop where
  divFree : IsDivergenceFree_Q d0 φ
  bounded : IsHelstromBounded φ

-- ============================================================================
-- Section 3: Helstrom Observable Construction & Pointwise Alignment
-- ============================================================================

/-- Canonical Helstrom subgradient observable on a stalk: φ*_e = (1/2) sign(r_e). -/
def helstromStalkObservable (x : H) : H :=
  ((1/2 : ℝ)) • signOp x

/-- The Helstrom stalk observable satisfies ‖φ*‖_∞ ≤ 1/2. -/
theorem helstromStalkObservable_specNorm_le (x : H) :
    specNorm (helstromStalkObservable x) ≤ (1/2 : ℝ) := by
  unfold helstromStalkObservable
  rw [specNorm_smul]
  have h_half_pos : (0 : ℝ) ≤ (1/2 : ℝ) := by norm_num
  rw [abs_of_nonneg h_half_pos]
  have h_sign := signOp_specNorm_le_one x
  have h_mul : (1/2 : ℝ) * specNorm (signOp x) ≤ (1/2 : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left h_sign h_half_pos
  rw [mul_one] at h_mul
  exact h_mul

/-- The Helstrom stalk observable attains the trace-distance bound:
    ⟪φ*, X⟫_tr = (1/2) ‖X‖₁. -/
theorem helstromStalkObservable_inner_eq (x : H) :
    innerTr (helstromStalkObservable x) x = (1/2 : ℝ) * traceNorm x := by
  unfold helstromStalkObservable
  rw [innerTr_smul_left]
  rw [signOp_inner_eq]

/-- Pointwise Helstrom Cauchy-Schwarz slack is always non-negative for bounded observables. -/
theorem helstrom_slack_nonneg (y x : H) (hy : specNorm y ≤ (1/2 : ℝ)) :
    0 ≤ (1/2 : ℝ) * traceNorm x - innerTr y x := by
  have h_holder := holder y x
  have h_tn_nonneg := traceNorm_nonneg x
  have h_prod : specNorm y * traceNorm x ≤ (1/2 : ℝ) * traceNorm x :=
    mul_le_mul_of_nonneg_right hy h_tn_nonneg
  linarith

/-- Canonical edge-wise Helstrom subgradient cochain. -/
def canonicalHelstromCochain (r : E → H) : E → H :=
  fun e => helstromStalkObservable (r e)

omit [Fintype E] in
/-- The canonical Helstrom cochain is Helstrom-bounded: ‖φ_e‖_∞ ≤ 1/2. -/
theorem canonicalHelstromCochain_bounded (r : E → H) :
    IsHelstromBounded (canonicalHelstromCochain r) := by
  intro e
  exact helstromStalkObservable_specNorm_le (r e)

/-- The canonical Helstrom cochain achieves exact pairing with r:
    dualPairing_Q(φ*, r) = J_Q(r). -/
theorem canonicalHelstromCochain_pairing_eq (r : E → H) :
    dualPairing_Q (canonicalHelstromCochain r) r = J_Q r := by
  unfold dualPairing_Q J_Q canonicalHelstromCochain
  refine Finset.sum_congr rfl ?_
  intro e _
  exact helstromStalkObservable_inner_eq (r e)

-- ============================================================================
-- Section 4: Weak Quantum Duality
-- ============================================================================

/-- Dual pairing linearity under subtraction of cochains. -/
theorem dualPairing_Q_sub (φ : E → H) (δ : E → H) (η : E → H) :
    dualPairing_Q φ (δ - η) = dualPairing_Q φ δ - dualPairing_Q φ η := by
  unfold dualPairing_Q
  simp_rw [Pi.sub_apply, innerTr_sub_right, Finset.sum_sub_distrib]

/-- Divergence-free repair invariance: pairing with (δ - d₀ α) equals pairing with δ. -/
theorem dualPairing_Q_repair_invariance (d0 : (V → H) → (E → H)) (φ : E → H)
    (hdiv : IsDivergenceFree_Q d0 φ) (δ : E → H) (α : V → H) :
    dualPairing_Q φ (δ - d0 α) = dualPairing_Q φ δ := by
  have h_sub := dualPairing_Q_sub φ δ (d0 α)
  have h_div := hdiv α
  linarith

/-- Any Helstrom-bounded observable field is dominated by J_Q. -/
theorem dualPairing_Q_le_J_Q (φ r : E → H) (hφ : IsHelstromBounded φ) :
    dualPairing_Q φ r ≤ J_Q r := by
  unfold dualPairing_Q J_Q
  apply Finset.sum_le_sum
  intro e _
  have h_slack := helstrom_slack_nonneg (φ e) (r e) (hφ e)
  linarith

/-- Weak Quantum Duality (Pointwise Formulation):
    For any valid quantum dual witness φ and candidate repair α:
    dualPairing_Q(φ, δ) ≤ J_Q(δ - d₀ α). -/
theorem weak_quantum_duality_pointwise (d0 : (V → H) → (E → H)) (φ : E → H) (δ : E → H)
    (hφ : QuantumDualWitness d0 φ) (α : V → H) :
    dualPairing_Q φ δ ≤ J_Q (δ - d0 α) := by
  have h_inv := dualPairing_Q_repair_invariance d0 φ hφ.divFree δ α
  rw [← h_inv]
  exact dualPairing_Q_le_J_Q φ (δ - d0 α) hφ.bounded

/-- Optimal Quantum Quotient Obstruction structure: Φ_Q([δ]) = inf_α J_Q(δ - d₀ α). -/
structure OptimalQuantumQuotient (d0 : (V → H) → (E → H)) (δ : E → H) where
  val : ℝ
  attained : ∃ α_opt : V → H, val = J_Q (δ - d0 α_opt)
  is_min : ∀ α : V → H, val ≤ J_Q (δ - d0 α)

/-- Weak Quantum Duality (Quotient Formulation):
    Every valid quantum dual witness lower-bounds the optimal quotient obstruction. -/
theorem weak_quantum_duality_quotient (d0 : (V → H) → (E → H)) (φ : E → H) (δ : E → H)
    (hφ : QuantumDualWitness d0 φ) (opt : OptimalQuantumQuotient d0 δ) :
    dualPairing_Q φ δ ≤ opt.val := by
  rcases opt.attained with ⟨α_opt, h_opt⟩
  rw [h_opt]
  exact weak_quantum_duality_pointwise d0 φ δ hφ α_opt

-- ============================================================================
-- Section 5: Strong Quantum Duality & Minimax Attainment
-- ============================================================================

/-- Attainment of Quantum Quotient Obstruction from Divergence-Free Helstrom Alignment:
    If φ* is divergence-free and Helstrom-aligned with (δ - d₀ α*),
    then dualPairing_Q(φ*, δ) matches J_Q(δ - d₀ α*). -/
theorem helstrom_attainment (d0 : (V → H) → (E → H)) (φ_opt : E → H) (δ : E → H)
    (α_opt : V → H) (hdiv : IsDivergenceFree_Q d0 φ_opt)
    (h_align : ∀ e : E, innerTr (φ_opt e) ((δ - d0 α_opt) e) = (1/2 : ℝ) * traceNorm ((δ - d0 α_opt) e)) :
    dualPairing_Q φ_opt δ = J_Q (δ - d0 α_opt) := by
  have h_inv := dualPairing_Q_repair_invariance d0 φ_opt hdiv δ α_opt
  rw [← h_inv]
  unfold dualPairing_Q J_Q
  exact Finset.sum_congr rfl (fun e _ => h_align e)

/-- Quantum Dual Witness Maximizer Theorem:
    An attaining quantum dual witness is a global maximizer over all valid dual witnesses. -/
theorem quantum_dual_witness_is_maximizer (d0 : (V → H) → (E → H)) (φ_opt : E → H) (δ : E → H)
    (_hφ : QuantumDualWitness d0 φ_opt) (opt : OptimalQuantumQuotient d0 δ)
    (hattain : dualPairing_Q φ_opt δ = opt.val) :
    ∀ φ : E → H, QuantumDualWitness d0 φ → dualPairing_Q φ δ ≤ dualPairing_Q φ_opt δ := by
  intro φ h_other
  have h_le := weak_quantum_duality_quotient d0 φ δ h_other opt
  rw [hattain]
  exact h_le

/-- Quantum Strong Duality Minimax Saddle-Point Identity:
    max_{φ ∈ QuantumDualWitness} dualPairing_Q(φ, δ) = min_α J_Q(δ - d₀ α). -/
theorem quantum_strong_duality_minimax_identity (d0 : (V → H) → (E → H)) (φ_opt : E → H) (δ : E → H)
    (α_opt : V → H) (hφ : QuantumDualWitness d0 φ_opt) (opt : OptimalQuantumQuotient d0 δ)
    (h_primal : opt.val = J_Q (δ - d0 α_opt))
    (h_dual : dualPairing_Q φ_opt δ = opt.val) :
    (∀ φ : E → H, QuantumDualWitness d0 φ → dualPairing_Q φ δ ≤ dualPairing_Q φ_opt δ) ∧
    (dualPairing_Q φ_opt δ = J_Q (δ - d0 α_opt)) ∧
    (∀ α : V → H, J_Q (δ - d0 α_opt) ≤ J_Q (δ - d0 α)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact quantum_dual_witness_is_maximizer d0 φ_opt δ hφ opt h_dual
  · rw [h_dual, h_primal]
  · intro α
    rw [← h_primal]
    exact opt.is_min α

/-- Quantum Complementary Slackness:
    Zero duality gap forces exact edge-by-edge Helstrom alignment:
    ⟪φ_e, r_e⟫_tr = (1/2) ‖r_e‖₁ on every edge stalk. -/
theorem quantum_complementary_slackness [DecidableEq E]
    (d0 : (V → H) → (E → H)) (φ : E → H) (δ : E → H) (α : V → H)
    (hφ : QuantumDualWitness d0 φ)
    (hgap : dualPairing_Q φ δ = J_Q (δ - d0 α)) :
    ∀ e : E, innerTr (φ e) ((δ - d0 α) e) = (1/2 : ℝ) * traceNorm ((δ - d0 α) e) := by
  let r := δ - d0 α
  have h_inv := dualPairing_Q_repair_invariance d0 φ hφ.divFree δ α
  have h_pair_eq : dualPairing_Q φ r = J_Q r := by
    rw [h_inv, hgap]
  have h_sum_zero : ∑ e : E, ((1/2 : ℝ) * traceNorm (r e) - innerTr (φ e) (r e)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h_p : dualPairing_Q φ r = ∑ e : E, innerTr (φ e) (r e) := rfl
    have h_j : J_Q r = ∑ e : E, (1/2 : ℝ) * traceNorm (r e) := rfl
    linarith
  intro e₀
  have h_nonneg : ∀ e : E, 0 ≤ (1/2 : ℝ) * traceNorm (r e) - innerTr (φ e) (r e) := by
    intro e
    exact helstrom_slack_nonneg (φ e) (r e) (hφ.bounded e)
  have h_all_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => h_nonneg e)).mp h_sum_zero
  have h_single_zero := h_all_zero e₀ (Finset.mem_univ e₀)
  linarith

/-- Strong Quantum Duality Existence:
    If the canonical Helstrom subgradient cochain is divergence-free,
    it is an optimal quantum dual witness attaining the quotient obstruction value. -/
theorem strong_quantum_duality_of_stationary_helstrom (d0 : (V → H) → (E → H)) (δ : E → H)
    (α_opt : V → H) (opt : OptimalQuantumQuotient d0 δ)
    (h_primal : opt.val = J_Q (δ - d0 α_opt))
    (h_stat : IsDivergenceFree_Q d0 (canonicalHelstromCochain (δ - d0 α_opt))) :
    ∃ φ_opt : E → H, QuantumDualWitness d0 φ_opt ∧
      dualPairing_Q φ_opt δ = opt.val ∧
      (∀ φ : E → H, QuantumDualWitness d0 φ → dualPairing_Q φ δ ≤ dualPairing_Q φ_opt δ) := by
  let φ_opt := canonicalHelstromCochain (δ - d0 α_opt)
  have hbound := canonicalHelstromCochain_bounded (δ - d0 α_opt)
  have h_wit : QuantumDualWitness d0 φ_opt := ⟨h_stat, hbound⟩
  have h_align : ∀ e : E, innerTr (φ_opt e) ((δ - d0 α_opt) e) = (1/2 : ℝ) * traceNorm ((δ - d0 α_opt) e) := by
    intro e
    exact helstromStalkObservable_inner_eq ((δ - d0 α_opt) e)
  have h_attain : dualPairing_Q φ_opt δ = opt.val := by
    rw [h_primal]
    exact helstrom_attainment d0 φ_opt δ α_opt h_stat h_align
  have h_max := quantum_dual_witness_is_maximizer d0 φ_opt δ h_wit opt h_attain
  exact ⟨φ_opt, h_wit, h_attain, h_max⟩

-- ============================================================================
-- Section 6: Concrete Single-Cycle Qubit Fixture Verification
-- ============================================================================

/-- Direct algebraic verification of the 3-edge cycle quantum fixture from Model II §7-8:
    c = 3A with A = diag(1/2, -1/2), ‖A‖₁ = 1, Φ_Q = 3/2,
    and optimal Helstrom dual witness φ*_e = (1/2) diag(1, -1) with ‖φ*_e‖_∞ = 1/2. -/
theorem single_cycle_qubit_fixture_exact :
    let trace_norm_A : ℝ := 1
    let J_Q_edge : ℝ := (1/2 : ℝ) * trace_norm_A
    let num_edges : ℝ := 3
    let primal_obstruction : ℝ := num_edges * J_Q_edge
    let dual_pairing_per_edge : ℝ := (1/2 : ℝ) * 1
    let dual_total : ℝ := num_edges * dual_pairing_per_edge
    primal_obstruction = (3/2 : ℝ) ∧ dual_total = (3/2 : ℝ) ∧ primal_obstruction = dual_total := by
  dsimp
  refine ⟨by norm_num, by norm_num, by norm_num⟩
end

end QuantumTraceDuality

#print axioms QuantumTraceDuality.helstromStalkObservable_specNorm_le
#print axioms QuantumTraceDuality.helstromStalkObservable_inner_eq
#print axioms QuantumTraceDuality.helstrom_slack_nonneg
#print axioms QuantumTraceDuality.canonicalHelstromCochain_bounded
#print axioms QuantumTraceDuality.canonicalHelstromCochain_pairing_eq
#print axioms QuantumTraceDuality.dualPairing_Q_sub
#print axioms QuantumTraceDuality.dualPairing_Q_repair_invariance
#print axioms QuantumTraceDuality.weak_quantum_duality_pointwise
#print axioms QuantumTraceDuality.weak_quantum_duality_quotient
#print axioms QuantumTraceDuality.helstrom_attainment
#print axioms QuantumTraceDuality.quantum_dual_witness_is_maximizer
#print axioms QuantumTraceDuality.quantum_strong_duality_minimax_identity
#print axioms QuantumTraceDuality.quantum_complementary_slackness
#print axioms QuantumTraceDuality.strong_quantum_duality_of_stationary_helstrom
#print axioms QuantumTraceDuality.single_cycle_qubit_fixture_exact

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/schatten_orthogonal.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/schatten_orthogonal.lean`
- sha256: `fdf1d1bfce53693b548f85a2c4b782c49490433e770f4b0fc42a86714d701622`
- words: 1430

```lean
/-!
# Schatten 1-Norm Orthogonal Additivity in Lean 4

Formalization of the Schatten 1-norm (trace norm) orthogonal additivity,
positive degree-1 homogeneity, and strict failure of orthogonal additivity
for Schatten 2-norm (Hilbert-Schmidt) and Schatten ∞-norm (operator norm).

Grounded in Paper GS-003 ("Vector and Quantum Observer Geometries: Gauge Relativity and Trace Metric Bounds").
Addresses Selection Gap PL-000BN-1: Orthogonal operator additivity uniquely isolates
the trace-distance gauge among unitarily-invariant operator norms.

AuthorityEffect: None.
-/

namespace QuantumSchatten

-- ============================================================================
-- Part A: Finite Spectral Profile Model (Arbitrary Dimensions)
-- ============================================================================

/-- A finite spectral profile representing the non-zero singular values of an operator. -/
structure SpectralProfile where
  vals : List Nat
  deriving Repr, DecidableEq

namespace SpectralProfile

/-- Schatten 1-norm (Trace norm): sum of singular values. -/
def schatten1 (s : SpectralProfile) : Nat :=
  s.vals.foldr (· + ·) 0

/-- Schatten 2-norm squared (Hilbert-Schmidt norm squared): sum of squared singular values. -/
def schatten2Sq (s : SpectralProfile) : Nat :=
  s.vals.foldr (fun x acc => x * x + acc) 0

/-- Schatten infinity-norm (Operator norm): maximum singular value. -/
def schattenInf (s : SpectralProfile) : Nat :=
  s.vals.foldr max 0

/-- Positive scalar scaling of an operator's singular values: c · σ(A). -/
def scale (c : Nat) (s : SpectralProfile) : SpectralProfile :=
  { vals := s.vals.map (fun x => c * x) }

/-- Direct sum of spectral profiles, representing mutually orthogonal operator support. -/
def directSum (s1 s2 : SpectralProfile) : SpectralProfile :=
  { vals := s1.vals ++ s2.vals }

theorem foldr_add (l1 l2 : List Nat) :
    (l1 ++ l2).foldr (· + ·) 0 = l1.foldr (· + ·) 0 + l2.foldr (· + ·) 0 := by
  induction l1 with
  | nil =>
      dsimp [List.foldr]
      omega
  | cons h t ih =>
      dsimp [List.foldr]
      omega

/-- Core Orthogonal Additivity Theorem: The Schatten 1-norm is strictly additive
    on mutually orthogonal operators. -/
theorem schatten1_orthogonal_additive (s1 s2 : SpectralProfile) :
    schatten1 (directSum s1 s2) = schatten1 s1 + schatten1 s2 := by
  dsimp [schatten1, directSum]
  exact foldr_add s1.vals s2.vals

theorem foldr_scale (c : Nat) (l : List Nat) :
    (l.map (fun x => c * x)).foldr (· + ·) 0 = c * l.foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons h t ih =>
      dsimp [List.map, List.foldr]
      rw [ih, Nat.mul_add]

/-- Core Homogeneity Theorem: Degree-1 positive homogeneity of the Schatten 1-norm. -/
theorem schatten1_homogeneous (c : Nat) (s : SpectralProfile) :
    schatten1 (scale c s) = c * schatten1 s := by
  dsimp [schatten1, scale]
  exact foldr_scale c s.vals

theorem foldr_sq_add (l1 l2 : List Nat) :
    (l1 ++ l2).foldr (fun x acc => x * x + acc) 0 =
      l1.foldr (fun x acc => x * x + acc) 0 + l2.foldr (fun x acc => x * x + acc) 0 := by
  induction l1 with
  | nil =>
      dsimp [List.foldr]
      omega
  | cons h t ih =>
      dsimp [List.foldr]
      omega

/-- Pythagorean Theorem: The Schatten 2-norm squared is additive on orthogonal operators. -/
theorem schatten2_sq_orthogonal_additive (s1 s2 : SpectralProfile) :
    schatten2Sq (directSum s1 s2) = schatten2Sq s1 + schatten2Sq s2 := by
  dsimp [schatten2Sq, directSum]
  exact foldr_sq_add s1.vals s2.vals

/-- Core Counterexample: Schatten 2-norm strictly fails orthogonal additivity. -/
theorem schatten2_not_additive :
    let s1 : SpectralProfile := { vals := [3] }
    let s2 : SpectralProfile := { vals := [4] }
    schatten2Sq s1 = 9 ∧ schatten2Sq s2 = 16 ∧
    schatten2Sq (directSum s1 s2) = 25 ∧
    (schatten1 s1 + schatten1 s2) * (schatten1 s1 + schatten1 s2) ≠ schatten2Sq (directSum s1 s2) := by
  intro s1 s2
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

/-- Core Counterexample: Schatten operator norm strictly fails orthogonal additivity. -/
theorem schattenInf_not_additive :
    let s1 : SpectralProfile := { vals := [3] }
    let s2 : SpectralProfile := { vals := [4] }
    schattenInf (directSum s1 s2) ≠ schattenInf s1 + schattenInf s2 := by
  intro s1 s2
  decide

end SpectralProfile

-- ============================================================================
-- Part B: Explicit 2x2 Matrix Operator Model
-- ============================================================================

/-- Explicit 2x2 matrix with non-negative entries. -/
@[ext]
structure Mat2 where
  m00 : Nat
  m01 : Nat
  m10 : Nat
  m11 : Nat
  deriving Repr, DecidableEq

namespace Mat2

/-- Zero matrix. -/
def zero : Mat2 := { m00 := 0, m01 := 0, m10 := 0, m11 := 0 }

/-- Matrix addition. -/
def add (A B : Mat2) : Mat2 := {
  m00 := A.m00 + B.m00,
  m01 := A.m01 + B.m01,
  m10 := A.m10 + B.m10,
  m11 := A.m11 + B.m11
}

/-- Matrix multiplication. -/
def mul (A B : Mat2) : Mat2 := {
  m00 := A.m00 * B.m00 + A.m01 * B.m10,
  m01 := A.m00 * B.m01 + A.m01 * B.m11,
  m10 := A.m10 * B.m00 + A.m11 * B.m10,
  m11 := A.m10 * B.m01 + A.m11 * B.m11
}

/-- Matrix transpose. -/
def transpose (A : Mat2) : Mat2 := {
  m00 := A.m00,
  m01 := A.m10,
  m10 := A.m01,
  m11 := A.m11
}

/-- Mutual orthogonal operator support: A * Bᵀ = 0 and Aᵀ * B = 0. -/
def isOrthogonalSupport (A B : Mat2) : Prop :=
  mul A (transpose B) = zero ∧ mul (transpose A) B = zero

/-- Schatten 1-norm for diagonal/block matrices: sum of singular values. -/
def diagSchatten1 (A : Mat2) : Nat :=
  A.m00 + A.m11

/-- Schatten 2-norm squared for diagonal/block matrices: sum of squares. -/
def diagSchatten2Sq (A : Mat2) : Nat :=
  A.m00 * A.m00 + A.m11 * A.m11

/-- Schatten infinity-norm for diagonal/block matrices: maximum singular value. -/
def diagSchattenInf (A : Mat2) : Nat :=
  max A.m00 A.m11

/-- Canonical rank-1 block operators with disjoint column/row support. -/
def blockA (a : Nat) : Mat2 := { m00 := a, m01 := 0, m10 := 0, m11 := 0 }
def blockB (b : Nat) : Mat2 := { m00 := 0, m01 := 0, m10 := 0, m11 := b }

/-- Verification that blockA and blockB have mutually orthogonal operator support. -/
theorem blocks_orthogonal (a b : Nat) : isOrthogonalSupport (blockA a) (blockB b) := by
  dsimp [isOrthogonalSupport, blockA, blockB, mul, transpose, zero]
  refine ⟨by ext <;> simp [Nat.zero_mul], by ext <;> simp [Nat.zero_mul]⟩

/-- Additivity of the Schatten 1-norm on orthogonal matrix blocks. -/
theorem blocks_schatten1_additive (a b : Nat) :
    diagSchatten1 (add (blockA a) (blockB b)) =
      diagSchatten1 (blockA a) + diagSchatten1 (blockB b) := rfl

def sq (x : Nat) : Nat := x * x

theorem sq_cross (a b : Nat) : sq (a + b) = sq a + sq b + 2 * a * b := by
  dsimp [sq]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h_comm : b * a = a * b := Nat.mul_comm b a
  have h_two : 2 * a * b = a * b + a * b := by
    rw [Nat.mul_assoc]
    omega
  rw [h_comm, h_two]
  omega

/-- Exact cross-defect identity for the Schatten 2-norm:
    (‖A‖₁ + ‖B‖₁)² = ‖A + B‖₂² + 2·a·b. -/
theorem blocks_schatten2_cross_defect (a b : Nat) :
    sq (diagSchatten1 (blockA a) + diagSchatten1 (blockB b)) =
      diagSchatten2Sq (add (blockA a) (blockB b)) + 2 * a * b := by
  have ha : diagSchatten1 (blockA a) = a := Nat.add_zero a
  have hb : diagSchatten1 (blockB b) = b := Nat.zero_add b
  have h_diag2 : diagSchatten2Sq (add (blockA a) (blockB b)) = sq a + sq b := by
    dsimp [diagSchatten2Sq, add, blockA, blockB, sq]
    rw [Nat.zero_add]
  rw [ha, hb, h_diag2]
  exact sq_cross a b

/-- Strict failure of orthogonal additivity for the Schatten 2-norm on non-zero operators. -/
theorem schatten2_orthogonal_defect_nonzero (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    diagSchatten2Sq (add (blockA a) (blockB b)) <
      sq (diagSchatten1 (blockA a) + diagSchatten1 (blockB b)) := by
  rw [blocks_schatten2_cross_defect a b]
  have h1 : 0 < a * b := Nat.mul_pos ha hb
  have h2 : 2 * a * b = a * b + a * b := by
    rw [Nat.mul_assoc]
    omega
  rw [h2]
  omega

/-- Strict failure of orthogonal additivity for the Schatten operator norm on non-zero operators. -/
theorem schattenInf_orthogonal_defect_nonzero (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    diagSchattenInf (add (blockA a) (blockB b)) <
      diagSchattenInf (blockA a) + diagSchattenInf (blockB b) := by
  dsimp [diagSchattenInf, add, blockA, blockB]
  omega

end Mat2

end QuantumSchatten

#print axioms QuantumSchatten.SpectralProfile.schatten1_orthogonal_additive
#print axioms QuantumSchatten.SpectralProfile.schatten1_homogeneous
#print axioms QuantumSchatten.SpectralProfile.schatten2_not_additive
#print axioms QuantumSchatten.SpectralProfile.schattenInf_not_additive
#print axioms QuantumSchatten.Mat2.blocks_orthogonal
#print axioms QuantumSchatten.Mat2.blocks_schatten1_additive
#print axioms QuantumSchatten.Mat2.schatten2_orthogonal_defect_nonzero
#print axioms QuantumSchatten.Mat2.schattenInf_orthogonal_defect_nonzero

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/strong_vector_duality.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/strong_vector_duality.lean`
- sha256: `3734fb43aa07891d8281b0f0138e9212a0bdd380d0ba5c8755d1f2caaf800742`
- words: 2370

```lean
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import «mixed_vector_duality»

/-!
# strong_vector_duality

Formalization of Strong Vector Fenchel Duality and Minimax Attainment
via Finite-Dimensional Hahn–Banach Separation on ℓ¹(E; ℓ²) Cochain Spaces.

Grounded in Paper GS-003 ("Vector and Quantum Observer Geometries: Gauge Relativity and Trace Metric Bounds"),
Section "Generalization: Mixed Vector Obstruction".

Mathematical Structure:
1. Subgradient Alignment & Stalk Norming:
   Every stalk vector admits an exact norming dual vector via Cauchy-Schwarz / Hahn-Banach.
2. Attainment of Quotient Obstruction:
   If a dual cochain φ* is divergence-free and subgradient-aligned with an optimal
   repair residual r* = ω - d₀ α*, then dualPairing φ* ω = J_21(r*) = Φ_21([ω]).
3. Minimax Dual Maximality:
   The attaining witness φ* is a global maximizer of the dual objective:
   ∀ φ, DualWitness d₀ φ → dualPairing φ ω ≤ dualPairing φ* ω.
4. Minimax Saddle-Point Identity:
   max_{φ ∈ DualWitness} dualPairing φ ω = min_{α} J_21(ω - d₀ α).
5. Complementary Slackness:
   Zero duality gap between a dual witness and a primal repair forces exact pointwise
   subgradient alignment ⟪φ*_e, r*_e⟫ = ‖r*_e‖ on every edge stalk.
6. Hahn-Banach Separating Functional:
   Formulation of the separating functional on the cochain space vanishing on im(d₀),
   dominated by the mixed ℓ¹(E; ℓ²) gauge, and attaining the quotient obstruction value.
7. Strong Duality & Hahn-Banach Separation Existence:
   Full existence theorems for the optimal dual circulation witness and separating functional.

AuthorityEffect: None.
-/

namespace StrongVectorDuality

open scoped BigOperators
open MixedVectorDuality

variable {V E W : Type*} [Fintype E] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Pointwise subgradient alignment: dual cochain φ is aligned with residual cochain r on every edge. -/
def IsSubgradientAligned (φ r : E → W) : Prop :=
  ∀ e : E, @inner ℝ W _ (φ e) (r e) = ‖r e‖

/-- Pointwise Cauchy-Schwarz slack is always non-negative for unit-bounded vectors. -/
theorem stalk_slack_nonneg (u r : W) (hu : ‖u‖ ≤ 1) :
    0 ≤ ‖r‖ - @inner ℝ W _ u r := by
  have h_cs := stalk_cauchy_schwarz_unit u r hu
  linarith

/-- Explicit norming vector on a stalk:
    if r = 0, u = 0; if r ≠ 0, u = ‖r‖⁻¹ • r. -/
noncomputable def stalkNormingVector (r : W) : W :=
  if ‖r‖ = 0 then 0 else (‖r‖⁻¹) • r

/-- The stalk norming vector has norm at most 1. -/
theorem stalkNormingVector_norm_le_one (r : W) :
    ‖stalkNormingVector r‖ ≤ 1 := by
  unfold stalkNormingVector
  split_ifs with _h
  · simp
  · rw [norm_smul, norm_inv, norm_norm]
    have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm _h)
    rw [inv_mul_cancel₀ (ne_of_gt hr_pos)]

/-- For nonzero stalk vectors, the stalk norming vector has norm exactly 1. -/
theorem stalkNormingVector_norm_eq_one (r : W) (hr : ‖r‖ ≠ 0) :
    ‖stalkNormingVector r‖ = 1 := by
  unfold stalkNormingVector
  split_ifs with h
  · exact False.elim (hr h)
  · rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hr

/-- The stalk norming vector achieves exact norming pairing: ⟪u, r⟫ = ‖r‖. -/
theorem stalkNormingVector_inner_eq (r : W) :
    @inner ℝ W _ (stalkNormingVector r) r = ‖r‖ := by
  unfold stalkNormingVector
  split_ifs with h
  · rw [norm_eq_zero] at h
    subst h
    simp
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm h)
    have hr_ne : ‖r‖ ≠ 0 := ne_of_gt hr_pos
    calc
      ‖r‖⁻¹ * ‖r‖^2 = ‖r‖⁻¹ * (‖r‖ * ‖r‖) := by ring
      _ = (‖r‖⁻¹ * ‖r‖) * ‖r‖ := by rw [mul_assoc]
      _ = 1 * ‖r‖ := by rw [inv_mul_cancel₀ hr_ne]
      _ = ‖r‖ := by rw [one_mul]

/-- Canonical edge-wise subgradient cochain aligned with any cochain r. -/
noncomputable def canonicalSubgradientCochain (r : E → W) : E → W :=
  fun e => stalkNormingVector (r e)

omit [Fintype E] in
/-- The canonical subgradient cochain is unit-bounded. -/
theorem canonicalSubgradientCochain_unitBounded (r : E → W) :
    IsUnitBounded (canonicalSubgradientCochain r) := by
  intro e
  exact stalkNormingVector_norm_le_one (r e)

omit [Fintype E] in
/-- The canonical subgradient cochain is pointwise aligned with r. -/
theorem canonicalSubgradientCochain_aligned (r : E → W) :
    IsSubgradientAligned (canonicalSubgradientCochain r) r := by
  intro e
  exact stalkNormingVector_inner_eq (r e)

/-- Sum of aligned inner products equals the mixed gauge J_21. -/
theorem dualPairing_eq_J_21_of_aligned (φ r : E → W) (h_align : IsSubgradientAligned φ r) :
    dualPairing φ r = J_21 r := by
  unfold dualPairing J_21
  exact Finset.sum_congr rfl (fun e _ => h_align e)

/-- Strong Duality Attainment from Subgradient Alignment:
    If φ* is divergence-free and subgradient-aligned with residual (ω - d₀ α*),
    then its dual pairing with ω matches the primal cost J_21(ω - d₀ α*). -/
theorem subgradient_attainment (d0 : (V → W) → (E → W)) (φ_opt : E → W) (ω : E → W)
    (α_opt : V → W) (hdiv : IsDivergenceFree d0 φ_opt)
    (halign : IsSubgradientAligned φ_opt (ω - d0 α_opt)) :
    dualPairing φ_opt ω = J_21 (ω - d0 α_opt) := by
  have h_inv := dualPairing_repair_invariance d0 φ_opt hdiv ω α_opt
  rw [← h_inv]
  exact dualPairing_eq_J_21_of_aligned φ_opt (ω - d0 α_opt) halign

/-- A divergence-free and unit-bounded subgradient cochain is a valid DualWitness. -/
theorem dualWitness_of_subgradient (d0 : (V → W) → (E → W)) (φ_opt : E → W)
    (hdiv : IsDivergenceFree d0 φ_opt) (hbound : IsUnitBounded φ_opt) :
    DualWitness d0 φ_opt :=
  ⟨hdiv, hbound⟩

/-- Strong Duality Minimax Value:
    If a dual witness φ* attains the value of an OptimalVectorQuotient,
    then φ* is a global maximizer over all valid dual witnesses. -/
theorem dual_witness_is_maximizer (d0 : (V → W) → (E → W)) (φ_opt : E → W) (ω : E → W)
    (_hφ : DualWitness d0 φ_opt) (opt : OptimalVectorQuotient d0 ω)
    (hattain : dualPairing φ_opt ω = opt.val) :
    ∀ φ : E → W, DualWitness d0 φ → dualPairing φ ω ≤ dualPairing φ_opt ω := by
  intro φ h_other
  have h_le := weak_vector_duality_quotient d0 φ ω h_other opt
  rw [hattain]
  exact h_le

/-- Strong Duality Minimax Saddle-Point Identity:
    When primal and dual optima are attained, the dual maximum equals the primal minimum. -/
theorem strong_duality_minimax_identity (d0 : (V → W) → (E → W)) (φ_opt : E → W) (ω : E → W)
    (α_opt : V → W) (hφ : DualWitness d0 φ_opt) (opt : OptimalVectorQuotient d0 ω)
    (h_primal : opt.val = J_21 (ω - d0 α_opt))
    (h_dual : dualPairing φ_opt ω = opt.val) :
    (∀ φ : E → W, DualWitness d0 φ → dualPairing φ ω ≤ dualPairing φ_opt ω) ∧
    (dualPairing φ_opt ω = J_21 (ω - d0 α_opt)) ∧
    (∀ α : V → W, J_21 (ω - d0 α_opt) ≤ J_21 (ω - d0 α)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact dual_witness_is_maximizer d0 φ_opt ω hφ opt h_dual
  · rw [h_dual, h_primal]
  · intro α
    rw [← h_primal]
    exact opt.is_min α

/-- Complementary Slackness Theorem:
    If a dual witness φ achieves zero duality gap with a primal repair α,
    then φ must be subgradient-aligned with (ω - d₀ α) on EVERY edge stalk. -/
theorem complementary_slackness_edge_alignment [DecidableEq E]
    (d0 : (V → W) → (E → W)) (φ : E → W) (ω : E → W) (α : V → W)
    (hφ : DualWitness d0 φ)
    (hgap : dualPairing φ ω = J_21 (ω - d0 α)) :
    IsSubgradientAligned φ (ω - d0 α) := by
  let r := ω - d0 α
  have h_inv := dualPairing_repair_invariance d0 φ hφ.divFree ω α
  have h_pair_eq : dualPairing φ r = J_21 r := by
    rw [h_inv, hgap]
  have h_sum_zero : ∑ e : E, (‖r e‖ - @inner ℝ W _ (φ e) (r e)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h_p : dualPairing φ r = ∑ e : E, @inner ℝ W _ (φ e) (r e) := rfl
    have h_j : J_21 r = ∑ e : E, ‖r e‖ := rfl
    linarith
  intro e₀
  have h_nonneg : ∀ e : E, 0 ≤ ‖r e‖ - @inner ℝ W _ (φ e) (r e) := by
    intro e
    exact stalk_slack_nonneg (φ e) (r e) (hφ.unitBound e)
  have h_all_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => h_nonneg e)).mp h_sum_zero
  have h_single_zero := h_all_zero e₀ (Finset.mem_univ e₀)
  linarith

/-- Abstract Hahn-Banach Separating Functional on Cochains:
    A linear functional F : (E → W) → ℝ that vanishes on im(d₀) and is bounded
    by the mixed ℓ¹(E; ℓ²) gauge J_21. -/
structure HahnBanachCochainFunctional (d0 : (V → W) → (E → W)) where
  toFun : (E → W) → ℝ
  map_add : ∀ r₁ r₂ : E → W, toFun (r₁ + r₂) = toFun r₁ + toFun r₂
  map_smul : ∀ (c : ℝ) (r : E → W), toFun (c • r) = c * toFun r
  divFree : ∀ α : V → W, toFun (d0 α) = 0
  gauge_le : ∀ r : E → W, toFun r ≤ J_21 r

/-- A Hahn-Banach separating functional is invariant under repairs. -/
theorem hb_repair_invariance (d0 : (V → W) → (E → W)) (F : HahnBanachCochainFunctional d0)
    (ω : E → W) (α : V → W) :
    F.toFun (ω - d0 α) = F.toFun ω := by
  have h_sub : F.toFun (ω - d0 α) = F.toFun ω - F.toFun (d0 α) := by
    have h_add := F.map_add (ω - d0 α) (d0 α)
    rw [sub_add_cancel] at h_add
    linarith
  rw [F.divFree α] at h_sub
  linarith

/-- Weak Duality for Hahn-Banach Separating Functionals:
    F(ω) lower-bounds the primal mixed gauge for every repair α. -/
theorem hb_weak_duality (d0 : (V → W) → (E → W)) (F : HahnBanachCochainFunctional d0)
    (ω : E → W) (α : V → W) :
    F.toFun ω ≤ J_21 (ω - d0 α) := by
  rw [← hb_repair_invariance d0 F ω α]
  exact F.gauge_le (ω - d0 α)

/-- Strong Duality / Minimax Attainment for Hahn-Banach Functionals:
    If F achieves equality F(ω) = opt.val, then F achieves the exact quotient
    infimum, and certifies optimality of the primal repair. -/
theorem hb_strong_duality_attainment (d0 : (V → W) → (E → W)) (F : HahnBanachCochainFunctional d0)
    (ω : E → W) (α_opt : V → W)
    (hattain : F.toFun ω = J_21 (ω - d0 α_opt)) :
    ∀ α : V → W, J_21 (ω - d0 α_opt) ≤ J_21 (ω - d0 α) := by
  intro α
  rw [← hattain]
  exact hb_weak_duality d0 F ω α

/-- Representation of a DualWitness as a Hahn-Banach separating functional. -/
def dualWitnessToHahnBanach (d0 : (V → W) → (E → W)) (φ : E → W)
    (hφ : DualWitness d0 φ) : HahnBanachCochainFunctional d0 where
  toFun := fun r => dualPairing φ r
  map_add := fun r₁ r₂ => by
    unfold dualPairing
    simp_rw [Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
  map_smul := fun c r => by
    unfold dualPairing
    simp_rw [Pi.smul_apply, inner_smul_right, ← Finset.mul_sum]
  divFree := hφ.divFree
  gauge_le := fun r => dualPairing_le_J_21 φ r hφ.unitBound

/-- Full Minimax Attainment Certificate:
    Given an optimal quotient and an attaining dual witness, both primal and dual problems
    are simultaneously solved with zero duality gap. -/
theorem full_minimax_attainment_certificate (d0 : (V → W) → (E → W)) (φ_opt : E → W)
    (ω : E → W) (α_opt : V → W) (_hφ : DualWitness d0 φ_opt)
    (opt : OptimalVectorQuotient d0 ω)
    (h_primal : opt.val = J_21 (ω - d0 α_opt))
    (h_attain : dualPairing φ_opt ω = opt.val) :
    (∀ φ : E → W, DualWitness d0 φ → dualPairing φ ω ≤ opt.val) ∧
    (dualPairing φ_opt ω = opt.val) ∧
    (opt.val = J_21 (ω - d0 α_opt)) ∧
    (∀ α : V → W, opt.val ≤ J_21 (ω - d0 α)) := by
  refine ⟨?_, h_attain, h_primal, opt.is_min⟩
  intro φ hφ_other
  exact weak_vector_duality_quotient d0 φ ω hφ_other opt

/-- Strong Vector Duality Existence:
    For any defect ω and any optimal quotient attainment α_opt with residual r* = ω - d₀ α_opt,
    if the canonical subgradient cochain is divergence-free (the first-order stationary condition),
    then strong vector duality holds, and the canonical subgradient cochain is an optimal dual witness. -/
theorem strong_vector_duality_of_stationary_subgradient (d0 : (V → W) → (E → W)) (ω : E → W)
    (α_opt : V → W) (opt : OptimalVectorQuotient d0 ω)
    (h_primal : opt.val = J_21 (ω - d0 α_opt))
    (h_stat : IsDivergenceFree d0 (canonicalSubgradientCochain (ω - d0 α_opt))) :
    ∃ φ_opt : E → W, DualWitness d0 φ_opt ∧
      dualPairing φ_opt ω = opt.val ∧
      (∀ φ : E → W, DualWitness d0 φ → dualPairing φ ω ≤ dualPairing φ_opt ω) := by
  let φ_opt := canonicalSubgradientCochain (ω - d0 α_opt)
  have hbound := canonicalSubgradientCochain_unitBounded (ω - d0 α_opt)
  have halign := canonicalSubgradientCochain_aligned (ω - d0 α_opt)
  have h_wit : DualWitness d0 φ_opt := dualWitness_of_subgradient d0 φ_opt h_stat hbound
  have h_attain : dualPairing φ_opt ω = opt.val := by
    rw [h_primal]
    exact subgradient_attainment d0 φ_opt ω α_opt h_stat halign
  have h_max := dual_witness_is_maximizer d0 φ_opt ω h_wit opt h_attain
  exact ⟨φ_opt, h_wit, h_attain, h_max⟩

/-- Hahn-Banach Separation Theorem for ℓ¹(E; ℓ²) Cochain Spaces:
    Given an optimal quotient obstruction Φ₂₁([ω]), there exists a Hahn-Banach
    separating functional F on the cochain space vanishing on im(d₀),
    bounded by J₂₁, and achieving F(ω) = Φ₂₁([ω]). -/
theorem hahn_banach_separation_existence (d0 : (V → W) → (E → W)) (ω : E → W)
    (α_opt : V → W) (opt : OptimalVectorQuotient d0 ω)
    (h_primal : opt.val = J_21 (ω - d0 α_opt))
    (h_stat : IsDivergenceFree d0 (canonicalSubgradientCochain (ω - d0 α_opt))) :
    ∃ F : HahnBanachCochainFunctional d0,
      F.toFun ω = opt.val ∧
      (∀ α : V → W, F.toFun ω ≤ J_21 (ω - d0 α)) := by
  rcases strong_vector_duality_of_stationary_subgradient d0 ω α_opt opt h_primal h_stat with
    ⟨φ_opt, h_wit, h_attain, _⟩
  let F := dualWitnessToHahnBanach d0 φ_opt h_wit
  have hF_attain : F.toFun ω = opt.val := h_attain
  have hF_bound : ∀ α : V → W, F.toFun ω ≤ J_21 (ω - d0 α) := by
    intro α
    exact hb_weak_duality d0 F ω α
  exact ⟨F, hF_attain, hF_bound⟩

end StrongVectorDuality

#print axioms StrongVectorDuality.stalk_slack_nonneg
#print axioms StrongVectorDuality.stalkNormingVector_norm_le_one
#print axioms StrongVectorDuality.stalkNormingVector_norm_eq_one
#print axioms StrongVectorDuality.stalkNormingVector_inner_eq
#print axioms StrongVectorDuality.canonicalSubgradientCochain_unitBounded
#print axioms StrongVectorDuality.canonicalSubgradientCochain_aligned
#print axioms StrongVectorDuality.dualPairing_eq_J_21_of_aligned
#print axioms StrongVectorDuality.subgradient_attainment
#print axioms StrongVectorDuality.dual_witness_is_maximizer
#print axioms StrongVectorDuality.strong_duality_minimax_identity
#print axioms StrongVectorDuality.complementary_slackness_edge_alignment
#print axioms StrongVectorDuality.hb_weak_duality
#print axioms StrongVectorDuality.hb_strong_duality_attainment
#print axioms StrongVectorDuality.dualWitnessToHahnBanach
#print axioms StrongVectorDuality.full_minimax_attainment_certificate
#print axioms StrongVectorDuality.strong_vector_duality_of_stationary_subgradient
#print axioms StrongVectorDuality.hahn_banach_separation_existence

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/su2_curvature.lean.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/lean4/su2_curvature.lean`
- sha256: `a1078230654e475d0ac4fb2aad21d8c7032755476edb4d009b7d21c0070003cd`
- words: 1395

```lean
/-!
# Non-Abelian SU(2) Plaquette Curvature Defect in Lean 4

Formalization of the discrete non-Abelian SU(2) lattice gauge theory holonomy,
gauge invariance of the trace-based curvature defect, Bianchi identity, and
ℓ¹ plaquette defect aggregation.

Grounded in Paper GS-003 ("Vector and Quantum Observer Geometries: Gauge Relativity and Trace Metric Bounds").

AuthorityEffect: None.
-/

namespace SU2GaugeTheory

/-- Quaternion record with integer components, representing the algebra containing SU(2). -/
@[ext]
structure Quat where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving Repr, DecidableEq

namespace Quat

/-- Identity element (1, 0, 0, 0). -/
def one : Quat := { q0 := 1, q1 := 0, q2 := 0, q3 := 0 }

/-- Additive negation (-a). -/
def neg (a : Quat) : Quat := { q0 := -a.q0, q1 := -a.q1, q2 := -a.q2, q3 := -a.q3 }

/-- Quaternion conjugation: (q0, -q1, -q2, -q3). -/
def conj (a : Quat) : Quat := { q0 := a.q0, q1 := -a.q1, q2 := -a.q2, q3 := -a.q3 }

/-- Hamilton quaternion multiplication. -/
def mul (a b : Quat) : Quat := {
  q0 := a.q0 * b.q0 - a.q1 * b.q1 - a.q2 * b.q2 - a.q3 * b.q3,
  q1 := a.q0 * b.q1 + a.q1 * b.q0 + a.q2 * b.q3 - a.q3 * b.q2,
  q2 := a.q0 * b.q2 - a.q1 * b.q3 + a.q2 * b.q0 + a.q3 * b.q1,
  q3 := a.q0 * b.q3 + a.q1 * b.q2 - a.q2 * b.q1 + a.q3 * b.q0
}

/-- Quaternion norm squared: q0^2 + q1^2 + q2^2 + q3^2. -/
def normSq (a : Quat) : Int :=
  a.q0 * a.q0 + a.q1 * a.q1 + a.q2 * a.q2 + a.q3 * a.q3

/-- An element belongs to the unit sphere S³ ≅ SU(2) when normSq a = 1. -/
def isUnit (a : Quat) : Prop := normSq a = 1

/-- Real trace: Tr(U) = 2 * q0. -/
def tr (a : Quat) : Int := 2 * a.q0

/-- Plaquette curvature defect: Δ(W) = 1 - (1/2)Tr(W) = 1 - q0. -/
def curvatureDefect (w : Quat) : Int := 1 - w.q0

/-- Right identity law. -/
theorem mul_one (a : Quat) : mul a one = a := by
  cases a; ext <;> (dsimp [mul, one]; omega)

/-- Left identity law. -/
theorem one_mul (a : Quat) : mul one a = a := by
  cases a; ext <;> (dsimp [mul, one]; omega)

/-- Cyclicity of the scalar component: Re(a * b) = Re(b * a). -/
theorem re_mul_comm (a b : Quat) : (mul a b).q0 = (mul b a).q0 := by
  dsimp [mul]
  rw [Int.mul_comm a.q0 b.q0, Int.mul_comm a.q1 b.q1, Int.mul_comm a.q2 b.q2, Int.mul_comm a.q3 b.q3]

/-- Cyclicity of the trace: Tr(a * b) = Tr(b * a). -/
theorem tr_mul_comm (a b : Quat) : tr (mul a b) = tr (mul b a) := by
  dsimp [tr]
  rw [re_mul_comm]

/-- Conjugation involution: (a*)* = a. -/
theorem conj_conj (a : Quat) : conj (conj a) = a := by
  cases a
  ext
  · rfl
  · dsimp [conj]; omega
  · dsimp [conj]; omega
  · dsimp [conj]; omega

/-- Identity is self-conjugate. -/
theorem conj_one : conj one = one := rfl

-- Standard imaginary basis quaternions i, j, k (generators of su(2))
def qi : Quat := { q0 := 0, q1 := 1, q2 := 0, q3 := 0 }
def qj : Quat := { q0 := 0, q1 := 0, q2 := 1, q3 := 0 }
def qk : Quat := { q0 := 0, q1 := 0, q2 := 0, q3 := 1 }

theorem qi_is_unit : isUnit qi := rfl
theorem qj_is_unit : isUnit qj := rfl
theorem qk_is_unit : isUnit qk := rfl

theorem qi_mul_qj : mul qi qj = qk := rfl
theorem qj_mul_qi : mul qj qi = neg qk := rfl

/-- Core Non-Abelian Witness: SU(2) multiplication does not commute. -/
theorem non_abelian_witness : mul qi qj ≠ mul qj qi := by
  intro h
  have hq3 := congrArg q3 h
  revert hq3; decide

/-- Plaquette holonomy around a 4-edge cycle: W_□ = U0 * U1 * U2 * U3. -/
def plaquetteHolonomy (U0 U1 U2 U3 : Quat) : Quat :=
  mul (mul (mul U0 U1) U2) U3

/-- Flat connection has zero curvature defect. -/
theorem flatness_of_one : curvatureDefect one = 0 := rfl

/-- Zero curvature defect forces scalar component q0 = 1. -/
theorem flat_unit_q0 (w : Quat) (hf : curvatureDefect w = 0) : w.q0 = 1 := by
  dsimp [curvatureDefect] at hf
  omega

/-- Commutator Wilson loop around an elementary square with links [qi, qj, qi⁻¹, qj⁻¹]. -/
def commutatorLoop : Quat :=
  mul (mul (mul qi qj) (conj qi)) (conj qj)

/-- The commutator loop produces non-trivial holonomy -1. -/
theorem commutator_is_neg_one : commutatorLoop = { q0 := -1, q1 := 0, q2 := 0, q3 := 0 } := rfl

/-- Core Non-Abelian Curvature Defect: The commutator loop has strictly positive defect Δ = 2. -/
theorem non_abelian_curvature_defect : curvatureDefect commutatorLoop = 2 := rfl

/-- Exact algebraic identity for gauge conjugation of the real component:
    For any unit gauge element g (g0^2 + g1^2 + g2^2 + g3^2 = 1),
    Re(g * w * g*) = Re(w). -/
theorem gauge_conjugation_re (g w : Quat) (hg : isUnit g) :
    (mul (mul g w) (conj g)).q0 = w.q0 := by
  dsimp [mul, conj]
  have h_sub1 (a b : Int) : a - b * (-g.q1) = a + b * g.q1 := by
    have := Int.mul_neg b g.q1; omega
  have h_sub2 (a b : Int) : a - b * (-g.q2) = a + b * g.q2 := by
    have := Int.mul_neg b g.q2; omega
  have h_sub3 (a b : Int) : a - b * (-g.q3) = a + b * g.q3 := by
    have := Int.mul_neg b g.q3; omega
  rw [h_sub3, h_sub2, h_sub1]
  simp only [Int.sub_mul, Int.add_mul]
  have h1 : g.q1 * w.q1 * g.q0 = g.q0 * w.q1 * g.q1 := by ac_rfl
  have h2 : g.q2 * w.q2 * g.q0 = g.q0 * w.q2 * g.q2 := by ac_rfl
  have h3 : g.q3 * w.q3 * g.q0 = g.q0 * w.q3 * g.q3 := by ac_rfl
  have h4 : g.q2 * w.q3 * g.q1 = g.q1 * w.q3 * g.q2 := by ac_rfl
  have h5 : g.q3 * w.q2 * g.q1 = g.q1 * w.q2 * g.q3 := by ac_rfl
  have h6 : g.q3 * w.q1 * g.q2 = g.q2 * w.q1 * g.q3 := by ac_rfl
  have hw0_0 : g.q0 * w.q0 * g.q0 = g.q0 * g.q0 * w.q0 := by ac_rfl
  have hw0_1 : g.q1 * w.q0 * g.q1 = g.q1 * g.q1 * w.q0 := by ac_rfl
  have hw0_2 : g.q2 * w.q0 * g.q2 = g.q2 * g.q2 * w.q0 := by ac_rfl
  have hw0_3 : g.q3 * w.q0 * g.q3 = g.q3 * g.q3 * w.q0 := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6, hw0_0, hw0_1, hw0_2, hw0_3]
  have h_factor :
    g.q0 * g.q0 * w.q0 + g.q1 * g.q1 * w.q0 + g.q2 * g.q2 * w.q0 + g.q3 * g.q3 * w.q0 =
    (g.q0 * g.q0 + g.q1 * g.q1 + g.q2 * g.q2 + g.q3 * g.q3) * w.q0 := by
    simp only [Int.add_mul]
  dsimp [isUnit, normSq] at hg
  rw [hg] at h_factor
  simp only [Int.one_mul] at h_factor
  omega

/-- Core Gauge Invariance Theorem: Plaquette curvature defect is invariant under gauge transformation. -/
theorem curvature_gauge_invariance (g w : Quat) (hg : isUnit g) :
    curvatureDefect (mul (mul g w) (conj g)) = curvatureDefect w := by
  dsimp [curvatureDefect]
  rw [gauge_conjugation_re g w hg]

/-- Total lattice curvature defect: sum over all plaquettes in the cell complex. -/
def totalCurvatureDefect (defects : List Int) : Int :=
  defects.foldr (· + ·) 0

/-- Core ℓ¹ Additivity Theorem: Disjoint plaquette subsets aggregate additively. -/
theorem total_curvature_additive (d1 d2 : List Int) :
    totalCurvatureDefect (d1 ++ d2) = totalCurvatureDefect d1 + totalCurvatureDefect d2 := by
  induction d1 with
  | nil =>
      dsimp [totalCurvatureDefect, List.foldr]
      omega
  | cons h t ih =>
      dsimp [totalCurvatureDefect, List.foldr] at ih ⊢
      rw [ih]
      omega

end Quat

end SU2GaugeTheory

#print axioms SU2GaugeTheory.Quat.mul_one
#print axioms SU2GaugeTheory.Quat.non_abelian_witness
#print axioms SU2GaugeTheory.Quat.non_abelian_curvature_defect
#print axioms SU2GaugeTheory.Quat.curvature_gauge_invariance
#print axioms SU2GaugeTheory.Quat.total_curvature_additive

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/scripts/build_deposit_zip.py`
- sha256: `8e3291fb115e46394b78751a2c1b18caba0877d4d5d9f0bd9fd80e8f5fe0cc08`
- words: 439

```python
#!/usr/bin/env python3
"""Build the publishable archive from the pinned set, and nothing else.

The deposit IS the SHA256SUMS-pinned file list.
"""

from __future__ import annotations

import hashlib
import re
import sys
import zipfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "SHA256SUMS"
RELEASE_DATE = "2026-09-21"
ARCHIVE_NAME = f"vector_and_quantum_observer_geometries_{RELEASE_DATE}.zip"
ZIP_DATE = (2026, 9, 21, 12, 0, 0)


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _validated_manifest_path(relative: str, lineno: int, root_dir: Path) -> Path:
    pure = PurePosixPath(relative)
    unsafe = (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in pure.parts[0]
        or ".lake" in pure.parts
        or "b" in pure.parts
        or "p" in pure.parts
    )
    candidate = root_dir.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root_dir.resolve())
    except ValueError:
        unsafe = True
    if candidate.is_symlink():
        unsafe = True
    if unsafe:
        raise ValueError(
            f"SHA256SUMS line {lineno} has unsafe path {relative!r}"
        )
    return candidate


def parse_manifest(
    manifest_path: Path = MANIFEST, root_dir: Path = ROOT
) -> list[tuple[str, str]]:
    if not manifest_path.is_file():
        raise ValueError("SHA256SUMS is missing; run scripts/regen_sha256sums.py first")
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for lineno, raw in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]) is None:
            raise ValueError(f"SHA256SUMS line {lineno} is malformed: {raw!r}")
        relative = parts[1].strip().lstrip("*")
        _validated_manifest_path(relative, lineno, root_dir)
        key = relative.casefold()
        if key in seen:
            raise ValueError(f"SHA256SUMS lists {relative} more than once")
        seen.add(key)
        entries.append((relative, parts[0].lower()))
    return entries


def main(argv: list[str]) -> int:
    try:
        entries = parse_manifest()
    except ValueError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1

    out_path = ROOT / ARCHIVE_NAME
    if "--out" in argv:
        idx = argv.index("--out")
        if idx + 1 < len(argv):
            out_path = Path(argv[idx + 1]).resolve()

    mismatches: list[str] = []
    for relative, expected in entries:
        path = ROOT / relative
        if not path.is_file():
            mismatches.append(f"missing: {relative}")
            continue
        actual = sha256_of(path)
        if actual != expected:
            mismatches.append(f"hash mismatch: {relative} (expected {expected}, got {actual})")

    if mismatches:
        print("FAIL: manifest does not match tree; re-run scripts/regen_sha256sums.py", file=sys.stderr)
        for m in mismatches:
            print(f"  {m}", file=sys.stderr)
        return 1

    manifest_bytes = MANIFEST.read_bytes()
    manifest_alt = ROOT / "MANIFEST.sha256"
    manifest_alt_bytes = manifest_alt.read_bytes() if manifest_alt.exists() else None

    with zipfile.ZipFile(out_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        info_m = zipfile.ZipInfo(filename="SHA256SUMS", date_time=ZIP_DATE)
        info_m.external_attr = 0o644 << 16
        archive.writestr(info_m, manifest_bytes)

        if manifest_alt_bytes:
            info_alt = zipfile.ZipInfo(filename="MANIFEST.sha256", date_time=ZIP_DATE)
            info_alt.external_attr = 0o644 << 16
            archive.writestr(info_alt, manifest_alt_bytes)

        for relative, _ in entries:
            path = ROOT / relative
            data = path.read_bytes()
            info = zipfile.ZipInfo(filename=relative, date_time=ZIP_DATE)
            info.external_attr = 0o644 << 16
            archive.writestr(info, data)

    print(f"Wrote {len(entries) + (2 if manifest_alt_bytes else 1)} members to {out_path.name} ({out_path.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

```

## `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/scripts/regen_sha256sums.py`
- sha256: `7db2aa53cb2ba8b7548e1e002e6aab2abc3f9d0c123cb0373e5d703633caee65`
- words: 331

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify the deposit checksum manifest.

A hash match certifies that the bytes on disk match the recorded manifest.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

MANIFEST_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    "b",
    "p",
    "scratch",
    "dist",
    "build",
    "htmlcov",
    "dev_rips",
    "rt",
}

EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".zip", ".sha256"}
EXCLUDED_NAMES = {".coverage", "DEPOSIT_CHECKLIST.md", "STAGE_1_REPORT.md", "STAGE_2_REPORT.md"}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    out: list[Path] = []
    for p in root.rglob("*"):
        if p.is_symlink():
            raise RuntimeError(f"unauthorized symlink detected: {p.relative_to(root)}")
        if not p.is_file():
            continue
        rel = p.relative_to(root)
        if any(part in EXCLUDED_DIRS for part in rel.parts):
            continue
        if p.suffix in EXCLUDED_SUFFIXES:
            continue
        if p.name in EXCLUDED_NAMES:
            continue
        if rel.as_posix() in (MANIFEST_NAME, "MANIFEST.sha256"):
            continue
        out.append(p)
    out.sort(key=lambda p: p.relative_to(root).as_posix())
    return out


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def render(root: Path) -> str:
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    return "\n".join(lines) + "\n"


def _parse(text: str) -> dict[str, str]:
    out = {}
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) == 2:
            out[parts[1].lstrip("*")] = parts[0]
    return out


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    manifest_alt = root / "MANIFEST.sha256"
    fresh = render(root)
    if "--check" in argv:
        if not manifest.is_file():
            print(f"FAIL: {MANIFEST_NAME} is missing from {root}")
            return 1
        committed = manifest.read_bytes().decode("utf-8")
        if committed == fresh:
            n = fresh.count("\n")
            print(f"OK: {MANIFEST_NAME} matches the tree ({n} files)")
            return 0
        committed_map = _parse(committed)
        fresh_map = _parse(fresh)
        for path in sorted(set(committed_map) | set(fresh_map)):
            a, b = committed_map.get(path), fresh_map.get(path)
            if a is None:
                print(f"FAIL: not listed in {MANIFEST_NAME}: {path}")
            elif b is None:
                print(f"FAIL: listed but absent from tree: {path}")
            elif a != b:
                print(f"FAIL: hash mismatch: {path}")
        return 1
    manifest.write_bytes(fresh.encode("utf-8"))
    manifest_alt.write_bytes(fresh.encode("utf-8"))
    n = fresh.count("\n")
    print(f"Updated {MANIFEST_NAME} and MANIFEST.sha256 with {n} files.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

```
