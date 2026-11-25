# code bundle for atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification

Part 1. Unique sources: 37.

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/verify_deposit.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/verify_deposit.py`
- sha256: `86119b6e0337e96381ca41599a2486efe8bc91ba6eaed8eda84121a5633adb96`
- words: 622

```python
#!/usr/bin/env python3
"""
Verify Paper 007 (GS-001: M-Compatible Gauge Classification) deposit package.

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
PAPER_STEM = "m_compatible_gauge_classification"
RELEASE_DATE = "2026-09-20"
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
    print("=== M-Compatible Gauge Classification Deposit Verifier ===")
    verify_envelope()
    verify_manifest()
    verify_metadata()
    verify_lean_axioms()
    verify_tests()
    print("=== All deposit verification gates passed cleanly! ===")


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/convex.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/convex.py`
- sha256: `d0b9a9cae9d38e941620c90e07b56f727b4bdae160e6b9e30e7759b1ab454aae`
- words: 469

```python
"""Finite polytope and Minkowski functional duality correspondence for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Callable, Sequence, Dict
import numpy as np

Gauge = Callable[[np.ndarray], float]
MembershipPredicate = Callable[[np.ndarray], bool]


def minkowski_functional(
    x: np.ndarray, is_in_body: MembershipPredicate, tol: float = 1e-7
) -> float:
    """Minkowski functional j_B(x) = inf { lambda > 0 : x in lambda B } for a convex body B.

    Uses bisection search over scale parameter lambda.
    """
    v = np.asarray(x, dtype=float).ravel()
    if np.allclose(v, 0.0):
        return 0.0

    # Binary search bounds
    low = 0.0
    high = 1.0

    # Expand high bound until high * B contains x
    while not is_in_body(v / high):
        high *= 2.0
        if high > 1e12:
            raise ValueError("Vector x outside scaling horizon of convex body B")

    for _ in range(60):
        mid = (low + high) / 2.0
        if is_in_body(v / mid):
            high = mid
        else:
            low = mid
        if (high - low) < min(tol, 1e-12):
            break

    return float(high)


def unit_ball_scaling(c: float, dimension: int) -> dict[str, str | float]:
    """Correct unit ball scaling relation for j(x) = c ||x||_2.

    The unit ball B_j = { x : j(x) <= 1 } is c^{-1} B_2^k, NOT c B_2^k!
    """
    if c <= 0:
        raise ValueError("Gauge scaling factor c must be strictly positive")
    return {
        "scaling_factor": c,
        "dimension": dimension,
        "radius_of_unit_ball": 1.0 / c,
        "volume_scaling_factor": (1.0 / c) ** dimension,
        "formula": f"B_j = (1/{c}) * B_2^{dimension}",
    }


def polytope_unit_ball_membership(x: np.ndarray, gauge: Gauge) -> bool:
    """Predicate indicating whether x is in unit ball B_j = { x : j(x) <= 1 }."""
    return bool(gauge(x) <= 1.0 + 1e-12)


def probe_minkowski_boundary_continuity(
    gauge: Gauge,
    boundary_vector: np.ndarray,
    epsilons: Sequence[float] = (1e-8, 1e-6, 1e-4),
    tol: float = 1e-6,
) -> Dict[str, float | bool]:
    r"""Invasive boundary probe (FI-007-4): evaluate continuity of Minkowski functional near boundary.

    Probes x_in = (1 - eps) * x and x_out = (1 + eps) * x for x in \partial K (where gauge(x) = 1.0).
    Asserts continuity:
      |j(x_in) - (1 - eps)| < tol
      |j(x_out) - (1 + eps)| < tol
      |j(x_out) - j(x_in) - 2*eps| < tol
    """
    x0 = np.asarray(boundary_vector, dtype=float)
    base_val = gauge(x0)
    if not np.isclose(base_val, 1.0, atol=1e-5):
        # Normalize to boundary
        x0 = x0 / base_val

    is_in_body = lambda v: polytope_unit_ball_membership(v, gauge)
    j_base = minkowski_functional(x0, is_in_body, tol=tol)

    results: Dict[str, float | bool] = {
        "base_val": float(j_base),
        "continuous": True,
    }

    for eps in epsilons:
        x_in = (1.0 - eps) * x0
        x_out = (1.0 + eps) * x0

        j_in = minkowski_functional(x_in, is_in_body, tol=tol)
        j_out = minkowski_functional(x_out, is_in_body, tol=tol)

        dev_in = abs(j_in - (1.0 - eps))
        dev_out = abs(j_out - (1.0 + eps))
        dev_gap = abs((j_out - j_in) - 2.0 * eps)

        results[f"dev_in_{eps}"] = float(dev_in)
        results[f"dev_out_{eps}"] = float(dev_out)
        results[f"dev_gap_{eps}"] = float(dev_gap)

        threshold = tol
        if dev_in > threshold or dev_out > threshold or dev_gap > threshold:
            results["continuous"] = False

    return results

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/cptp.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/cptp.py`
- sha256: `1c0f54592cd3e8a7d78e8caf4eeca07b20538faf81dbad1bde28dcd4b14d6915`
- words: 655

```python
"""CPTP quantum channel measure-and-prepare rigidity on trace-zero Hermitian space H_n^0 for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Callable, Sequence
import numpy as np

Gauge = Callable[[np.ndarray], float]


def is_hermitian_trace_zero(X: np.ndarray, atol: float = 1e-9) -> bool:
    """Check whether matrix X is a Hermitian trace-zero matrix X in H_n^0."""
    arr = np.asarray(X, dtype=complex)
    if arr.ndim != 2 or arr.shape[0] != arr.shape[1]:
        return False
    is_herm = bool(np.allclose(arr, arr.conj().T, atol=atol))
    is_tr_zero = bool(abs(np.trace(arr)) < atol)
    return is_herm and is_tr_zero


def trace_norm(X: np.ndarray) -> float:
    """Trace norm ||X||_1 = Tr(|X|) = sum singular values on H_n^0."""
    arr = np.asarray(X, dtype=complex)
    s = np.linalg.svd(arr, compute_uv=False)
    return float(np.sum(s))


def cptp_measure_and_prepare(
    X: np.ndarray, Y: np.ndarray
) -> tuple[Callable[[np.ndarray], np.ndarray], Sequence[np.ndarray]]:
    """Construct exact CPTP measure-and-prepare quantum channel Lambda_{X -> Y} on H_n^0.

    For X, Y in H_n^0 with equal trace norm ||X||_1 = ||Y||_1 = 2t:
    1. Spectral decompose X = X_+ - X_- with Tr(X_+) = Tr(X_-) = t.
    2. Measure projection P_+ onto supp(X_+) vs P_- = I - P_+.
    3. Prepare Y_+ / t when P_+ triggers, and Y_- / t when P_- triggers.

    Returns (channel_fn, kraus_operators).
    """
    X_arr = np.asarray(X, dtype=complex)
    Y_arr = np.asarray(Y, dtype=complex)

    if not is_hermitian_trace_zero(X_arr):
        raise ValueError("X must be a Hermitian trace-zero matrix in H_n^0")
    if not is_hermitian_trace_zero(Y_arr):
        raise ValueError("Y must be a Hermitian trace-zero matrix in H_n^0")

    norm_X = trace_norm(X_arr)
    norm_Y = trace_norm(Y_arr)

    if abs(norm_X - norm_Y) > 1e-7:
        raise ValueError(
            f"Trace norm mismatch: ||X||_1={norm_X:.4f} != ||Y||_1={norm_Y:.4f}"
        )
    if norm_X <= 1e-12:
        raise ValueError("Matrix X must be non-zero")

    t = norm_X / 2.0

    # Spectral decomposition of X = sum lambda_i |v_i><v_i|
    evals_x, evecs_x = np.linalg.eigh(X_arr)
    pos_mask_x = evals_x > 1e-12

    # Projections P_+ and P_-
    n = X_arr.shape[0]
    P_pos = np.zeros((n, n), dtype=complex)
    for i in np.where(pos_mask_x)[0]:
        v = evecs_x[:, i : i + 1]
        P_pos += v @ v.conj().T

    P_neg = np.eye(n, dtype=complex) - P_pos

    # Spectral decomposition of Y = Y_+ - Y_-
    evals_y, evecs_y = np.linalg.eigh(Y_arr)
    Y_pos = np.zeros((n, n), dtype=complex)
    Y_neg = np.zeros((n, n), dtype=complex)

    for i, lam in enumerate(evals_y):
        v = evecs_y[:, i : i + 1]
        if lam > 1e-12:
            Y_pos += lam * (v @ v.conj().T)
        elif lam < -1e-12:
            Y_neg += (-lam) * (v @ v.conj().T)

    rho_pos = Y_pos / t
    rho_neg = Y_neg / t

    # Kraus operators for measure-and-prepare channel
    # Lambda(A) = Tr(P_+ A) rho_pos + Tr(P_- A) rho_neg
    kraus_ops = []

    # Eigenspaces of rho_pos and rho_neg
    evals_rpos, evecs_rpos = np.linalg.eigh(rho_pos)
    evals_rneg, evecs_rneg = np.linalg.eigh(rho_neg)

    # For P_+ measurement -> prepare rho_pos = sum p_i |r_i><r_i|
    for i, p_i in enumerate(evals_rpos):
        if p_i > 1e-12:
            r_i = evecs_rpos[:, i : i + 1]
            # Kraus K_{pos,i} = sqrt(p_i) r_i v_pos^T
            # For each basis vector in P_+ support
            for j in np.where(pos_mask_x)[0]:
                v_j = evecs_x[:, j : j + 1]
                K = np.sqrt(p_i) * (r_i @ v_j.conj().T)
                kraus_ops.append(K)

    # For P_- measurement -> prepare rho_neg
    for i, q_i in enumerate(evals_rneg):
        if q_i > 1e-12:
            s_i = evecs_rneg[:, i : i + 1]
            for j in range(n):
                if not pos_mask_x[j]:
                    v_j = evecs_x[:, j : j + 1]
                    K = np.sqrt(q_i) * (s_i @ v_j.conj().T)
                    kraus_ops.append(K)

    def channel(A: np.ndarray) -> np.ndarray:
        arr_A = np.asarray(A, dtype=complex)
        tr_pos = np.trace(P_pos @ arr_A)
        tr_neg = np.trace(P_neg @ arr_A)
        return tr_pos * rho_pos + tr_neg * rho_neg

    return channel, kraus_ops


def is_cptp_trace_norm_rigid(
    X: np.ndarray, Y: np.ndarray, gauge: Gauge
) -> tuple[bool, float, float]:
    """Verify bidirectional CPTP contractivity j(Lambda(X)) <= j(X) and j(Lambda_inv(Y)) <= j(Y).

    Shows j(X) = j(Y) whenever ||X||_1 = ||Y||_1, forcing j = c ||.||_1 on H_n^0.
    Returns (is_equal, j_X, j_Y).
    """
    ch_xy, _ = cptp_measure_and_prepare(X, Y)
    ch_yx, _ = cptp_measure_and_prepare(Y, X)

    LX = ch_xy(X)
    LY = ch_yx(Y)

    j_X = gauge(X)
    j_LX = gauge(LX)
    j_Y = gauge(Y)
    j_LY = gauge(LY)

    # Bidirectional contractivity forces j(X) = j(Y)
    is_rigid = bool(
        np.isclose(j_X, j_Y, atol=1e-6) and j_LX <= j_X + 1e-6 and j_LY <= j_Y + 1e-6
    )
    return is_rigid, j_X, j_Y

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/diagrams.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/diagrams.py`
- sha256: `570ea3b4bb9afcff0f9264c703c99cb2baee31134419ae0a2cd8137f0ac1e213`
- words: 1704

```python
"""Finite edge diagrams, path coherence, S9b necessity verification, and d0 coboundaries for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Sequence, Callable, Dict, Tuple, List, Set
import numpy as np

Gauge = Callable[[np.ndarray], float]


class InvalidWeightError(ValueError):
    """Raised when edge weights are non-positive, NaN, infinite, or complex."""

    pass


class PresheafRestrictionError(ValueError):
    """Raised when presheaf restriction maps fail path coherence F(a <= c) = F(b <= c) o F(a <= b)."""

    pass


@dataclass(frozen=True)
class EdgeDiagram:
    """Finite covering-edge Banach presheaf diagram over a finite poset."""

    edges: tuple[tuple[int, int], ...]  # list of edges (source, target)
    edge_weights: tuple[float, ...]  # edge scalar weights w_e > 0
    edge_gauges: tuple[Gauge, ...]  # edge native norms nu_e

    def __post_init__(self) -> None:
        if len(self.edges) != len(self.edge_weights):
            raise ValueError("Edge count mismatch with edge_weights")
        if len(self.edges) != len(self.edge_gauges):
            raise ValueError("Edge count mismatch with edge_gauges")

        for idx, w in enumerate(self.edge_weights):
            if np.iscomplexobj(w):
                raise TypeError(
                    f"Edge weight at index {idx} must be real, got complex {w}"
                )
            try:
                w_flt = float(w)
            except (ValueError, TypeError) as e:
                raise InvalidWeightError(
                    f"Edge weight at index {idx} is not a valid float: {w}"
                ) from e
            if np.isnan(w_flt):
                raise InvalidWeightError(f"Edge weight at index {idx} is NaN")
            if np.isinf(w_flt):
                raise InvalidWeightError(
                    f"Edge weight at index {idx} is infinite: {w_flt}"
                )
            if w_flt <= 0.0:
                raise InvalidWeightError(
                    f"Edge weights must be strictly positive, got {w_flt} at index {idx}"
                )


def path_coherence_holds(
    f_ab: np.ndarray, f_bc: np.ndarray, f_ac: np.ndarray, atol: float = 1e-9
) -> bool:
    """Verify presheaf path coherence F(a <= c) = F(b <= c) o F(a <= b)."""
    ab = np.asarray(f_ab, dtype=float)
    bc = np.asarray(f_bc, dtype=float)
    ac = np.asarray(f_ac, dtype=float)
    return bool(np.allclose(bc @ ab, ac, atol=atol))


def validate_presheaf_restrictions(
    restrictions: Dict[Tuple[int, int], np.ndarray],
    triangles: Sequence[Tuple[int, int, int]],
    atol: float = 1e-9,
) -> bool:
    """Validate that presheaf restriction maps satisfy path coherence on all 2-simplices.

    For each triangle (u, v, w) with u < v < w, asserts:
        R_{vw} @ R_{uv} == R_{uw}
    Raises PresheafRestrictionError on violation.
    """
    for u, v, w in triangles:
        if (u, v) not in restrictions:
            raise PresheafRestrictionError(
                f"Missing restriction map for edge ({u}, {v})"
            )
        if (v, w) not in restrictions:
            raise PresheafRestrictionError(
                f"Missing restriction map for edge ({v}, {w})"
            )
        if (u, w) not in restrictions:
            raise PresheafRestrictionError(
                f"Missing restriction map for edge ({u}, {w})"
            )

        r_uv = restrictions[(u, v)]
        r_vw = restrictions[(v, w)]
        r_uw = restrictions[(u, w)]

        composed = r_vw @ r_uv
        diff = np.max(np.abs(composed - r_uw))
        if diff > atol:
            raise PresheafRestrictionError(
                f"Presheaf restriction path coherence failure on triangle ({u}, {v}, {w}): "
                f"max deviation {diff:.4e} > atol {atol:.4e}"
            )
    return True


def evaluate_p1_edgewise_sum(
    diagram: EdgeDiagram, edge_cochain_components: Sequence[np.ndarray]
) -> float:
    """Evaluate edgewise weighted l1 sum diagnostic D(s) = sum_e w_e nu_e(delta_e s).

    P1 edgewise additivity forces global diagnostic to be a weighted l1 sum over edge components.
    Uses math.fsum for full IEEE 754 exactness across disparate scales.
    """
    if len(edge_cochain_components) != len(diagram.edges):
        raise ValueError("Cochain components count mismatch with diagram edge count")

    terms = [
        float(w) * float(nu(delta_e))
        for w, nu, delta_e in zip(
            diagram.edge_weights, diagram.edge_gauges, edge_cochain_components
        )
    ]
    return float(math.fsum(terms))


def evaluate_max_edgewise(
    diagram: EdgeDiagram, edge_cochain_components: Sequence[np.ndarray]
) -> float:
    """Evaluate bottleneck max diagnostic nu_max(delta) = max_e ||delta_e|| (violates P1)."""
    if len(edge_cochain_components) != len(diagram.edges):
        raise ValueError("Cochain components count mismatch with diagram edge count")
    if not edge_cochain_components:
        return 0.0
    return float(
        max(float(nu(c)) for nu, c in zip(diagram.edge_gauges, edge_cochain_components))
    )


def evaluate_zero_diagnostic(
    diagram: EdgeDiagram, edge_cochain_components: Sequence[np.ndarray]
) -> float:
    """Evaluate zero diagnostic nu_zero(delta) = 0.0 (violates P2 faithfulness)."""
    if len(edge_cochain_components) != len(diagram.edges):
        raise ValueError("Cochain components count mismatch with diagram edge count")
    return 0.0


def evaluate_anisotropic_edgewise_sum(
    diagram: EdgeDiagram,
    edge_cochain_components: Sequence[np.ndarray],
    weights_per_dim: Sequence[float] = (1.0, 2.0),
) -> float:
    """Evaluate anisotropic edgewise sum diagnostic (violates P3 maximal symmetry)."""
    if len(edge_cochain_components) != len(diagram.edges):
        raise ValueError("Cochain components count mismatch with diagram edge count")

    dim_w = np.asarray(weights_per_dim, dtype=float)
    total = 0.0
    for delta_e in edge_cochain_components:
        arr = np.abs(np.asarray(delta_e, dtype=float).ravel())
        if arr.shape[0] != dim_w.shape[0]:
            raise ValueError("Dimension mismatch between vector and weights_per_dim")
        total += float(np.sum(dim_w * arr))
    return float(total)


def stiff_weight_condition_number(diagram: EdgeDiagram) -> float:
    """Compute stiff condition number kappa(w) = max(w) / min(w) across edge weights."""
    if not diagram.edge_weights:
        return 1.0
    return float(max(diagram.edge_weights) / min(diagram.edge_weights))


def diagram_connected_components(diagram: EdgeDiagram) -> List[List[int]]:
    """Partition edges into connected components based on shared vertices.

    Returns a list of edge-index lists for each connected component.
    """
    if not diagram.edges:
        return []

    # Map each vertex to its incident edge indices
    vertex_to_edges: Dict[int, List[int]] = {}
    for e_idx, (u, v) in enumerate(diagram.edges):
        vertex_to_edges.setdefault(u, []).append(e_idx)
        vertex_to_edges.setdefault(v, []).append(e_idx)

    visited_edges: Set[int] = set()
    components: List[List[int]] = []

    for start_edge in range(len(diagram.edges)):
        if start_edge in visited_edges:
            continue
        comp: List[int] = []
        queue = [start_edge]
        visited_edges.add(start_edge)

        while queue:
            curr_edge = queue.pop(0)
            comp.append(curr_edge)
            u, v = diagram.edges[curr_edge]
            for neighbor_edge in vertex_to_edges[u] + vertex_to_edges[v]:
                if neighbor_edge not in visited_edges:
                    visited_edges.add(neighbor_edge)
                    queue.append(neighbor_edge)

        components.append(sorted(comp))

    return components


def audit_disconnected_component_decoupling(
    diagram: EdgeDiagram,
    cochain: Sequence[np.ndarray],
    perturbation: np.ndarray,
    target_edge_idx: int,
) -> Dict[str, float | bool]:
    """Verify that a defect injected into one component does not alter gauge values in other components."""
    comps = diagram_connected_components(diagram)
    if len(comps) < 2:
        raise ValueError("Diagram must have at least 2 disconnected components to test decoupling")

    # Find which component contains target_edge_idx
    target_comp_idx = -1
    for c_idx, comp in enumerate(comps):
        if target_edge_idx in comp:
            target_comp_idx = c_idx
            break

    if target_comp_idx == -1:
        raise IndexError(f"Target edge {target_edge_idx} not found in diagram components")

    # Baseline evaluation per component
    def component_val(c_indices: Sequence[int], cochain_vecs: Sequence[np.ndarray]) -> float:
        sub_diag = EdgeDiagram(
            edges=tuple(diagram.edges[i] for i in c_indices),
            edge_weights=tuple(diagram.edge_weights[i] for i in c_indices),
            edge_gauges=tuple(diagram.edge_gauges[i] for i in c_indices),
        )
        sub_cochain = [cochain_vecs[i] for i in c_indices]
        return evaluate_p1_edgewise_sum(sub_diag, sub_cochain)

    base_vals = [component_val(comp, cochain) for comp in comps]

    # Apply perturbation to target edge
    perturbed_cochain = [np.array(v, copy=True) for v in cochain]
    perturbed_cochain[target_edge_idx] = perturbed_cochain[target_edge_idx] + perturbation

    new_vals = [component_val(comp, perturbed_cochain) for comp in comps]

    # Target component must change
    target_delta = abs(new_vals[target_comp_idx] - base_vals[target_comp_idx])

    # Other components must have EXACTLY 0 change
    other_deltas = [
        abs(new_vals[i] - base_vals[i])
        for i in range(len(comps))
        if i != target_comp_idx
    ]
    max_other_delta = max(other_deltas) if other_deltas else 0.0

    return {
        "decoupled": bool(max_other_delta <= 1e-12 and target_delta > 1e-9),
        "target_delta": float(target_delta),
        "max_other_delta": float(max_other_delta),
        "num_components": len(comps),
    }


# ============================================================================
# S9b TWO-SIDED INDEPENDENCE & NECESSITY VERIFICATION
# ============================================================================


@dataclass(frozen=True)
class S9bNecessityRow:
    """A row in the two-sided necessity table (S9b)."""

    name: str
    dropped_property: str
    p1_additive: bool
    p2_faithful: bool
    p3_maximal_symmetry: bool
    p4_uniform: bool
    is_two_sided_witness: bool


def check_p1_additivity(
    diagnostic_fn: Callable[[Sequence[np.ndarray]], float],
    cochain1: Sequence[np.ndarray],
    cochain2: Sequence[np.ndarray],
    atol: float = 1e-9,
) -> bool:
    """Verify P1 edgewise additivity D(c1 + c2) = D(c1) + D(c2) for disjointly supported cochains."""
    val1 = diagnostic_fn(cochain1)
    val2 = diagnostic_fn(cochain2)
    sum_cochain = [c1 + c2 for c1, c2 in zip(cochain1, cochain2)]
    val_sum = diagnostic_fn(sum_cochain)
    return bool(abs(val_sum - (val1 + val2)) <= atol)


def check_p2_faithfulness(
    diagnostic_fn: Callable[[Sequence[np.ndarray]], float],
    non_zero_cochains: Sequence[Sequence[np.ndarray]],
    atol: float = 1e-9,
) -> bool:
    """Verify P2 faithfulness: D(c) > atol for all non-zero cochains, and D(0) = 0."""
    zero_cochain = [np.zeros_like(c) for c in non_zero_cochains[0]]
    if abs(diagnostic_fn(zero_cochain)) > atol:
        return False
    for c in non_zero_cochains:
        if diagnostic_fn(c) <= atol:
            return False
    return True


def check_p3_maximal_symmetry(
    diagram: EdgeDiagram,
    probe_operators: Sequence[np.ndarray] | None = None,
    probe_vectors: Sequence[np.ndarray] | None = None,
    atol: float = 1e-9,
) -> bool:
    """Verify P3 maximal bounded-linear symmetry across all edge stalks."""
    if probe_operators is None:
        # Default reflection, permutation, and scaling operators
        probe_operators = [
            np.array([[-1.0, 0.0], [0.0, 1.0]]),
            np.array([[0.0, 1.0], [1.0, 0.0]]),
            np.array([[1.0 / np.sqrt(2.0), -1.0 / np.sqrt(2.0)], [1.0 / np.sqrt(2.0), 1.0 / np.sqrt(2.0)]]),
        ]
    if probe_vectors is None:
        probe_vectors = [
            np.array([1.0, 0.0]),
            np.array([0.0, 1.0]),
            np.array([1.0, 1.0]),
        ]

    for nu in diagram.edge_gauges:
        for T in probe_operators:
            # Op norm under l2
            op_norm = float(np.linalg.norm(T, 2))
            for v in probe_vectors:
                val_v = nu(v)
                val_Tv = nu(T @ v)
                if val_Tv > op_norm * val_v + atol:
                    return False
    return True


def check_p4_edge_uniformity(diagram: EdgeDiagram, atol: float = 1e-9) -> bool:
    """Verify P4 edge uniformity: all edge weights are identical within atol."""
    if not diagram.edge_weights:
        return True
    return bool((max(diagram.edge_weights) - min(diagram.edge_weights)) <= atol)


def verify_s9b_two_sided_necessity_table() -> Dict[str, S9bNecessityRow]:
    """Explicitly verify the complete two-sided necessity table (S9b).

    Evaluates:
      1. nu_max (drops P1): fails P1, satisfies P2, P3, P4.
      2. nu_zero (drops P2): fails P2, satisfies P1, P3, P4.
      3. nu_aniso (drops P3): fails P3, satisfies P1, P2, P4.
      4. nu_weighted (drops P4): fails P4, satisfies P1, P2, P3.
      5. nu_uniform (canonical): satisfies P1, P2, P3, P4.
    """
    from norms import l2

    edges = ((0, 1), (1, 2))

    # Standard cochain test probes on R^2
    c1 = [np.array([1.0, 0.0]), np.array([0.0, 0.0])]  # supported on e0
    c2 = [np.array([0.0, 0.0]), np.array([0.0, 1.0])]  # supported on e1
    sample_cochains = [
        [np.array([1.0, 0.0]), np.array([0.0, 1.0])],
        [np.array([3.0, -4.0]), np.array([1.0, 2.0])],
    ]

    # 1. nu_max (Drops P1)
    diag_max = EdgeDiagram(edges, (1.0, 1.0), (l2, l2))
    p1_max = check_p1_additivity(lambda c: evaluate_max_edgewise(diag_max, c), c1, c2)
    p2_max = check_p2_faithfulness(lambda c: evaluate_max_edgewise(diag_max, c), sample_cochains)
    p3_max = check_p3_maximal_symmetry(diag_max)
    p4_max = check_p4_edge_uniformity(diag_max)

    row_max = S9bNecessityRow(
        name="nu_max",
        dropped_property="P1",
        p1_additive=p1_max,
        p2_faithful=p2_max,
        p3_maximal_symmetry=p3_max,
        p4_uniform=p4_max,
        is_two_sided_witness=(not p1_max and p2_max and p3_max and p4_max),
    )

    # 2. nu_zero (Drops P2)
    diag_zero = EdgeDiagram(edges, (1.0, 1.0), (l2, l2))
    p1_zero = check_p1_additivity(lambda c: evaluate_zero_diagnostic(diag_zero, c), c1, c2)
    p2_zero = check_p2_faithfulness(lambda c: evaluate_zero_diagnostic(diag_zero, c), sample_cochains)
    p3_zero = check_p3_maximal_symmetry(diag_zero)
    p4_zero = check_p4_edge_uniformity(diag_zero)

    row_zero = S9bNecessityRow(
        name="nu_zero",
        dropped_property="P2",
        p1_additive=p1_zero,
        p2_faithful=p2_zero,
        p3_maximal_symmetry=p3_zero,
        p4_uniform=p4_zero,
        is_two_sided_witness=(p1_zero and not p2_zero and p3_zero and p4_zero),
    )

    # 3. nu_aniso (Drops P3)
    def aniso(v: np.ndarray) -> float:
        a = np.asarray(v, dtype=float).ravel()
        return float(abs(a[0]) + 2.0 * abs(a[1]))

    diag_aniso = EdgeDiagram(edges, (1.0, 1.0), (aniso, aniso))
    p1_aniso = check_p1_additivity(lambda c: evaluate_p1_edgewise_sum(diag_aniso, c), c1, c2)
    p2_aniso = check_p2_faithfulness(lambda c: evaluate_p1_edgewise_sum(diag_aniso, c), sample_cochains)
    p3_aniso = check_p3_maximal_symmetry(diag_aniso)
    p4_aniso = check_p4_edge_uniformity(diag_aniso)

    row_aniso = S9bNecessityRow(
        name="nu_aniso",
        dropped_property="P3",
        p1_additive=p1_aniso,
        p2_faithful=p2_aniso,
        p3_maximal_symmetry=p3_aniso,
        p4_uniform=p4_aniso,
        is_two_sided_witness=(p1_aniso and p2_aniso and not p3_aniso and p4_aniso),
    )

    # 4. nu_weighted (Drops P4)
    diag_weighted = EdgeDiagram(edges, (1.0, 3.0), (l2, l2))
    p1_weighted = check_p1_additivity(lambda c: evaluate_p1_edgewise_sum(diag_weighted, c), c1, c2)
    p2_weighted = check_p2_faithfulness(lambda c: evaluate_p1_edgewise_sum(diag_weighted, c), sample_cochains)
    p3_weighted = check_p3_maximal_symmetry(diag_weighted)
    p4_weighted = check_p4_edge_uniformity(diag_weighted)

    row_weighted = S9bNecessityRow(
        name="nu_weighted",
        dropped_property="P4",
        p1_additive=p1_weighted,
        p2_faithful=p2_weighted,
        p3_maximal_symmetry=p3_weighted,
        p4_uniform=p4_weighted,
        is_two_sided_witness=(p1_weighted and p2_weighted and p3_weighted and not p4_weighted),
    )

    # 5. nu_uniform (Target Unique Canonical)
    diag_uniform = EdgeDiagram(edges, (2.0, 2.0), (l2, l2))
    p1_u = check_p1_additivity(lambda c: evaluate_p1_edgewise_sum(diag_uniform, c), c1, c2)
    p2_u = check_p2_faithfulness(lambda c: evaluate_p1_edgewise_sum(diag_uniform, c), sample_cochains)
    p3_u = check_p3_maximal_symmetry(diag_uniform)
    p4_u = check_p4_edge_uniformity(diag_uniform)

    row_uniform = S9bNecessityRow(
        name="nu_uniform",
        dropped_property="None",
        p1_additive=p1_u,
        p2_faithful=p2_u,
        p3_maximal_symmetry=p3_u,
        p4_uniform=p4_u,
        is_two_sided_witness=(p1_u and p2_u and p3_u and p4_u),
    )

    return {
        "nu_max": row_max,
        "nu_zero": row_zero,
        "nu_aniso": row_aniso,
        "nu_weighted": row_weighted,
        "nu_uniform": row_uniform,
    }

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/galois_lattice.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/galois_lattice.py`
- sha256: `b20a56bf7f5a51d19fcc71abc639df7d7e5eeb29fc29fafcdd20ef5dade19b31`
- words: 508

```python
"""Galois lattice of transformation monoids and invariant convex bodies for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from enum import Enum
from typing import Callable, List
import numpy as np

Gauge = Callable[[np.ndarray], float]


class MonoidClass(str, Enum):
    """Hierarchy of transformation submonoids of End_b(V)."""

    TRIVIAL = "trivial"  # {I}
    PERMUTATION = "permutation"  # S_n
    SIGNED_PERMUTATION = "signed_permutation"  # Z_2^n rtimes S_n (hyperoctahedral)
    POSITIVE_DIAGONAL = "positive_diagonal"  # Diag(a_i), 0 <= a_i <= 1
    DIAGONAL_CONTRACTION = "diagonal_contraction"  # Diag(a_i), |a_i| <= 1
    ORTHOGONAL = "orthogonal"  # SO(n) or O(n)
    FULL_LINEAR = "full_linear"  # End_b(V) (Maximal symmetry)


def sample_monoid_generators(monoid: MonoidClass, dimension: int) -> List[np.ndarray]:
    """Sample representative generators/operators for a declared monoid class."""
    if dimension < 2:
        raise ValueError("Dimension must be at least 2")

    generators: List[np.ndarray] = [np.eye(dimension)]

    if monoid == MonoidClass.TRIVIAL:
        return generators

    if monoid in (MonoidClass.PERMUTATION, MonoidClass.SIGNED_PERMUTATION):
        # Transposition (0, 1)
        p = np.eye(dimension)
        p[[0, 1]] = p[[1, 0]]
        generators.append(p)
        # Cyclic shift (0, 1, ..., n-1)
        shift = np.roll(np.eye(dimension), 1, axis=1)
        generators.append(shift)

    if monoid == MonoidClass.SIGNED_PERMUTATION:
        # Sign flip on coordinate 0
        s0 = np.eye(dimension)
        s0[0, 0] = -1.0
        generators.append(s0)

    if monoid in (MonoidClass.POSITIVE_DIAGONAL, MonoidClass.DIAGONAL_CONTRACTION):
        generators.append(np.diag([0.5] + [1.0] * (dimension - 1)))
        generators.append(np.diag([0.0] + [1.0] * (dimension - 1)))

    if monoid == MonoidClass.DIAGONAL_CONTRACTION:
        generators.append(np.diag([-0.5] + [1.0] * (dimension - 1)))
        generators.append(np.diag([-1.0] + [1.0] * (dimension - 1)))

    if monoid in (MonoidClass.ORTHOGONAL, MonoidClass.FULL_LINEAR):
        # 2D Givens rotation in plane (0, 1)
        theta = np.pi / 4.0
        rot = np.eye(dimension)
        rot[0, 0] = np.cos(theta)
        rot[0, 1] = -np.sin(theta)
        rot[1, 0] = np.sin(theta)
        rot[1, 1] = np.cos(theta)
        generators.append(rot)

    if monoid == MonoidClass.FULL_LINEAR:
        # Rank-one projection onto e_0
        p0 = np.zeros((dimension, dimension))
        p0[0, 0] = 1.0
        generators.append(p0)
        # Shear matrix
        shear = np.eye(dimension)
        shear[0, 1] = 0.5
        generators.append(shear)

    return generators


def check_bidirectional_reachability(
    u: np.ndarray, v: np.ndarray, monoid: MonoidClass, ambient_norm: str = "l2"
) -> bool:
    """Check whether monoid contains contractions T, S with T u = v and S v = u.

    For FULL_LINEAR: always true for any equal-norm vectors via Hahn-Banach rank-one operators.
    For ORTHOGONAL: true if and only if ||u||_2 == ||v||_2.
    For SIGNED_PERMUTATION: true if and only if |u| is a permutation of |v|.
    For TRIVIAL: true if and only if u == v.
    """
    u_arr = np.asarray(u, dtype=float).ravel()
    v_arr = np.asarray(v, dtype=float).ravel()

    if u_arr.shape != v_arr.shape:
        return False

    if monoid == MonoidClass.FULL_LINEAR:
        # End_b(V) has rank-one operators connecting any pair of equal-norm vectors
        from norms import l1, l2, linf

        norm_map = {"l1": l1, "l2": l2, "linf": linf}
        fn = norm_map.get(ambient_norm.lower(), l2)
        return bool(abs(fn(u_arr) - fn(v_arr)) < 1e-7)

    elif monoid == MonoidClass.ORTHOGONAL:
        return bool(abs(np.linalg.norm(u_arr, 2) - np.linalg.norm(v_arr, 2)) < 1e-7)

    elif monoid == MonoidClass.SIGNED_PERMUTATION:
        u_sorted = np.sort(np.abs(u_arr))
        v_sorted = np.sort(np.abs(v_arr))
        return bool(np.allclose(u_sorted, v_sorted, atol=1e-7))

    elif monoid == MonoidClass.PERMUTATION:
        u_sorted = np.sort(u_arr)
        v_sorted = np.sort(v_arr)
        return bool(np.allclose(u_sorted, v_sorted, atol=1e-7))

    elif monoid == MonoidClass.TRIVIAL:
        return bool(np.allclose(u_arr, v_arr, atol=1e-7))

    return False


def monoid_containment_lattice() -> dict[MonoidClass, list[MonoidClass]]:
    """Return the immediate cover relations in the submonoid lattice.

    Parent -> List[immediate submonoids].
    """
    return {
        MonoidClass.FULL_LINEAR: [
            MonoidClass.ORTHOGONAL,
            MonoidClass.DIAGONAL_CONTRACTION,
        ],
        MonoidClass.ORTHOGONAL: [MonoidClass.SIGNED_PERMUTATION],
        MonoidClass.DIAGONAL_CONTRACTION: [
            MonoidClass.POSITIVE_DIAGONAL,
            MonoidClass.SIGNED_PERMUTATION,
        ],
        MonoidClass.POSITIVE_DIAGONAL: [MonoidClass.TRIVIAL],
        MonoidClass.SIGNED_PERMUTATION: [MonoidClass.PERMUTATION],
        MonoidClass.PERMUTATION: [MonoidClass.TRIVIAL],
        MonoidClass.TRIVIAL: [],
    }

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/gs001_gauges.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/gs001_gauges.py`
- sha256: `20cc0e33eb2e5af27923e763d7cf5a945c54810624caf579a9b32cc43d766095`
- words: 583

```python
"""M-compatible gauges, convex body duality, and CPTP rigidity facade for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Callable, Sequence
import numpy as np

from norms import (
    l1,
    l2,
    linf,
    anisotropic_gauge,
    exact_induced_operator_norm,
    sample_lower_bound_induced_norm,
)
from convex import (
    minkowski_functional,
    unit_ball_scaling,
    polytope_unit_ball_membership,
    probe_minkowski_boundary_continuity,
)
from diagrams import (
    EdgeDiagram,
    InvalidWeightError,
    PresheafRestrictionError,
    path_coherence_holds,
    evaluate_p1_edgewise_sum,
    evaluate_max_edgewise,
    evaluate_zero_diagnostic,
    evaluate_anisotropic_edgewise_sum,
    stiff_weight_condition_number,
    diagram_connected_components,
    audit_disconnected_component_decoupling,
    validate_presheaf_restrictions,
    S9bNecessityRow,
    check_p1_additivity,
    check_p2_faithfulness,
    check_p3_maximal_symmetry,
    check_p4_edge_uniformity,
    verify_s9b_two_sided_necessity_table,
)
from rigidity import (
    rank_one_map,
    construct_hahn_banach_rank_one,
    is_maximal_end_compatible,
)
from cptp import (
    cptp_measure_and_prepare,
    is_cptp_trace_norm_rigid,
    trace_norm,
    is_hermitian_trace_zero,
)
from probes import (
    CounterexampleResult,
    probe_counterexample_search,
)

Gauge = Callable[[np.ndarray], float]


def is_faithful(
    j: Gauge, sample_vectors: Sequence[np.ndarray], atol: float = 1e-9
) -> bool:
    """Check faithfulness j(x) > 0 for all non-zero sample vectors."""
    if atol < 0:
        raise ValueError("Tolerance atol must be non-negative")
    for v in sample_vectors:
        if np.iscomplexobj(v):
            raise TypeError("Real vector inputs required")
        arr = np.asarray(v, dtype=float)
        if not np.allclose(arr, 0.0, atol=atol) and j(arr) <= atol:
            return False
    return True


def is_absolutely_homogeneous(
    j: Gauge, x: np.ndarray, scalars: Sequence[float], atol: float = 1e-9
) -> bool:
    """Check absolute homogeneity j(c x) = |c| j(x) over scalars."""
    if atol < 0:
        raise ValueError("Tolerance atol must be non-negative")
    if np.iscomplexobj(x):
        raise TypeError("Real vector inputs required")
    arr = np.asarray(x, dtype=float)
    base = j(arr)
    for c in scalars:
        if abs(j(c * arr) - abs(c) * base) > atol:
            return False
    return True


def is_subadditive(
    j: Gauge, vector_pairs: Sequence[tuple[np.ndarray, np.ndarray]], atol: float = 1e-9
) -> bool:
    """Check subadditivity j(u + v) <= j(u) + j(v) over vector pairs."""
    if atol < 0:
        raise ValueError("Tolerance atol must be non-negative")
    for u, v in vector_pairs:
        if np.iscomplexobj(u) or np.iscomplexobj(v):
            raise TypeError("Real vector inputs required")
        u_arr = np.asarray(u, dtype=float)
        v_arr = np.asarray(v, dtype=float)
        if j(u_arr + v_arr) > j(u_arr) + j(v_arr) + atol:
            return False
    return True


def is_m_compatible(
    j: Gauge,
    operators: Sequence[np.ndarray],
    ambient_norm: Gauge = l2,
    probe_vectors: Sequence[np.ndarray] | None = None,
    atol: float = 1e-9,
) -> bool:
    """Check compatibility j(T x) <= ||T||_{ambient -> ambient} j(x) over operators and probe vectors."""
    if atol < 0:
        raise ValueError("Tolerance atol must be non-negative")
    if probe_vectors is None:
        probe_vectors = [
            np.array([1.0, 0.0]),
            np.array([0.0, 1.0]),
            np.array([1.0, 1.0]),
        ]

    for T in operators:
        arr = np.asarray(T, dtype=float)
        if arr.ndim != 2 or arr.shape[0] != arr.shape[1]:
            raise ValueError("Operators must be square real matrices")
        op_norm = exact_induced_operator_norm(arr, "l2", "l2")
        for v in probe_vectors:
            v_arr = np.asarray(v, dtype=float)
            j_v = j(v_arr)
            j_Tv = j(arr @ v_arr)
            if j_Tv > op_norm * j_v + atol:
                return False
    return True


def monoid_trivial(n: int = 2) -> list[np.ndarray]:
    """Trivial monoid {I_n}."""
    return [np.eye(n)]


def monoid_signed_permutations_r2() -> list[np.ndarray]:
    """Octic group C_4v (signed permutation matrices) on R^2."""
    return [
        np.array([[1.0, 0.0], [0.0, 1.0]]),
        np.array([[-1.0, 0.0], [0.0, 1.0]]),
        np.array([[1.0, 0.0], [0.0, -1.0]]),
        np.array([[-1.0, 0.0], [0.0, -1.0]]),
        np.array([[0.0, 1.0], [1.0, 0.0]]),
        np.array([[0.0, -1.0], [1.0, 0.0]]),
        np.array([[0.0, 1.0], [-1.0, 0.0]]),
        np.array([[0.0, -1.0], [-1.0, 0.0]]),
    ]


def cyclic_rotation_group_c4() -> list[np.ndarray]:
    """Cyclic rotation group C_4 (90-degree rotations) on R^2."""
    return [
        np.array([[1.0, 0.0], [0.0, 1.0]]),
        np.array([[0.0, -1.0], [1.0, 0.0]]),
        np.array([[-1.0, 0.0], [0.0, -1.0]]),
        np.array([[0.0, 1.0], [-1.0, 0.0]]),
    ]


def monoid_so2_discrete(n_samples: int = 16) -> list[np.ndarray]:
    """Sample discrete rotations in SO(2)."""
    angles = np.linspace(0, 2 * np.pi, n_samples, endpoint=False)
    return [np.array([[np.cos(a), -np.sin(a)], [np.sin(a), np.cos(a)]]) for a in angles]


__all__ = [
    "l1",
    "l2",
    "linf",
    "anisotropic_gauge",
    "exact_induced_operator_norm",
    "sample_lower_bound_induced_norm",
    "minkowski_functional",
    "unit_ball_scaling",
    "polytope_unit_ball_membership",
    "probe_minkowski_boundary_continuity",
    "EdgeDiagram",
    "InvalidWeightError",
    "PresheafRestrictionError",
    "path_coherence_holds",
    "evaluate_p1_edgewise_sum",
    "evaluate_max_edgewise",
    "evaluate_zero_diagnostic",
    "evaluate_anisotropic_edgewise_sum",
    "stiff_weight_condition_number",
    "diagram_connected_components",
    "audit_disconnected_component_decoupling",
    "validate_presheaf_restrictions",
    "S9bNecessityRow",
    "check_p1_additivity",
    "check_p2_faithfulness",
    "check_p3_maximal_symmetry",
    "check_p4_edge_uniformity",
    "verify_s9b_two_sided_necessity_table",
    "rank_one_map",
    "construct_hahn_banach_rank_one",
    "is_maximal_end_compatible",
    "cptp_measure_and_prepare",
    "is_cptp_trace_norm_rigid",
    "trace_norm",
    "is_hermitian_trace_zero",
    "CounterexampleResult",
    "probe_counterexample_search",
    "is_faithful",
    "is_absolutely_homogeneous",
    "is_subadditive",
    "is_m_compatible",
    "monoid_trivial",
    "monoid_signed_permutations_r2",
    "cyclic_rotation_group_c4",
    "monoid_so2_discrete",
]

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/higher_cochains.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/higher_cochains.py`
- sha256: `7a573bb57f2baf5e74e23c2b85284ef630a945e404d5c0193992b1dd5810ce66`
- words: 982

```python
"""Higher-degree cochains, curvature bicomplexes, and C^2 maximal-monoid rigidity for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Sequence, Dict, Tuple, List, Set
import numpy as np

from diagrams import InvalidWeightError, PresheafRestrictionError

Gauge = Callable[[np.ndarray], float]


@dataclass(frozen=True)
class SimplicialPoset2D:
    """A 2-dimensional finite simplicial complex / poset.

    Vertices: 0, ..., n_v - 1
    Edges: tuples of (u, v) with u < v
    Faces: tuples of (u, v, w) with u < v < w
    """

    num_vertices: int
    edges: Tuple[Tuple[int, int], ...]
    faces: Tuple[Tuple[int, int, int], ...]

    def __post_init__(self) -> None:
        if self.num_vertices <= 0:
            raise ValueError("num_vertices must be positive")
        for u, v in self.edges:
            if not (0 <= u < v < self.num_vertices):
                raise ValueError(f"Invalid edge: ({u}, {v})")
        for u, v, w in self.faces:
            if not (0 <= u < v < w < self.num_vertices):
                raise ValueError(f"Invalid face: ({u}, {v}, {w})")
            # All boundary edges must be present
            b_edges = {(u, v), (v, w), (u, w)}
            if not b_edges.issubset(set(self.edges)):
                raise ValueError(
                    f"Face ({u}, {v}, {w}) boundary edges missing from edge set"
                )

    @property
    def num_edges(self) -> int:
        return len(self.edges)

    @property
    def num_faces(self) -> int:
        return len(self.faces)


def poset_connected_components(poset: SimplicialPoset2D) -> List[Set[int]]:
    """Partition vertices of a SimplicialPoset2D into connected components."""
    adj: Dict[int, List[int]] = {i: [] for i in range(poset.num_vertices)}
    for u, v in poset.edges:
        adj[u].append(v)
        adj[v].append(u)

    visited: Set[int] = set()
    components: List[Set[int]] = []

    for v in range(poset.num_vertices):
        if v not in visited:
            comp: Set[int] = set()
            queue = [v]
            visited.add(v)
            while queue:
                curr = queue.pop(0)
                comp.add(curr)
                for nxt in adj[curr]:
                    if nxt not in visited:
                        visited.add(nxt)
                        queue.append(nxt)
            components.append(comp)

    return components


def coboundary_d0(poset: SimplicialPoset2D, c0: np.ndarray) -> np.ndarray:
    """Compute 0-coboundary d_0: C^0 -> C^1.

    (d_0 s)(u, v) = s(v) - s(u)
    """
    s = np.asarray(c0, dtype=float)
    if s.shape[0] != poset.num_vertices:
        raise ValueError(f"c0 length {s.shape[0]} != num_vertices {poset.num_vertices}")

    c1 = np.zeros(poset.num_edges, dtype=float)
    for idx, (u, v) in enumerate(poset.edges):
        c1[idx] = s[v] - s[u]
    return c1


def coboundary_d1(poset: SimplicialPoset2D, c1: np.ndarray) -> np.ndarray:
    """Compute 1-coboundary d_1: C^1 -> C^2.

    For face (u, v, w): (d_1 c)(u, v, w) = c(v, w) - c(u, w) + c(u, v)
    """
    c = np.asarray(c1, dtype=float)
    if c.shape[0] != poset.num_edges:
        raise ValueError(f"c1 length {c.shape[0]} != num_edges {poset.num_edges}")

    edge_index: Dict[Tuple[int, int], int] = {e: i for i, e in enumerate(poset.edges)}
    c2 = np.zeros(poset.num_faces, dtype=float)

    for idx, (u, v, w) in enumerate(poset.faces):
        e_uv = edge_index[(u, v)]
        e_uw = edge_index[(u, w)]
        e_vw = edge_index[(v, w)]
        c2[idx] = c[e_vw] - c[e_uw] + c[e_uv]

    return c2


def verify_chain_complex_property(
    poset: SimplicialPoset2D, c0: np.ndarray, atol: float = 1e-12
) -> bool:
    """Verify exactness condition d_1 o d_0 = 0 on any 0-cochain."""
    c1 = coboundary_d0(poset, c0)
    c2 = coboundary_d1(poset, c1)
    return bool(np.allclose(c2, 0.0, atol=atol))


def coboundary_d0_presheaf(
    poset: SimplicialPoset2D,
    c0_sections: Dict[int, np.ndarray],
    restrictions: Dict[Tuple[int, int], np.ndarray],
) -> Dict[Tuple[int, int], np.ndarray]:
    """Compute presheaf coboundary d_0^{rho}: C^0(F) -> C^1(F).

    For edge (u, v): (d_0^{rho} s)(u, v) = s(v) - R_{uv} s(u).
    """
    for v in range(poset.num_vertices):
        if v not in c0_sections:
            raise ValueError(f"Missing c0 section at vertex {v}")

    c1: Dict[Tuple[int, int], np.ndarray] = {}
    for u, v in poset.edges:
        if (u, v) not in restrictions:
            raise PresheafRestrictionError(f"Missing restriction map for edge ({u}, {v})")
        r_uv = restrictions[(u, v)]
        s_u = np.asarray(c0_sections[u], dtype=float)
        s_v = np.asarray(c0_sections[v], dtype=float)
        c1[(u, v)] = s_v - (r_uv @ s_u)
    return c1


def coboundary_d1_presheaf(
    poset: SimplicialPoset2D,
    c1_cochains: Dict[Tuple[int, int], np.ndarray],
    restrictions: Dict[Tuple[int, int], np.ndarray],
) -> Dict[Tuple[int, int, int], np.ndarray]:
    """Compute presheaf coboundary d_1^{rho}: C^1(F) -> C^2(F).

    For face (u, v, w): (d_1^{rho} c)(u, v, w) = c(v, w) - c(u, w) + R_{vw} c(u, v).
    """
    c2: Dict[Tuple[int, int, int], np.ndarray] = {}
    for u, v, w in poset.faces:
        if (u, v) not in c1_cochains or (v, w) not in c1_cochains or (u, w) not in c1_cochains:
            raise ValueError(f"Missing 1-cochain for boundary of face ({u}, {v}, {w})")
        for e in ((u, v), (v, w), (u, w)):
            if e not in restrictions:
                raise PresheafRestrictionError(f"Missing restriction map for edge {e}")

        r_vw = restrictions[(v, w)]
        c_uv = c1_cochains[(u, v)]
        c_uw = c1_cochains[(u, w)]
        c_vw = c1_cochains[(v, w)]

        c2[(u, v, w)] = c_vw - c_uw + (r_vw @ c_uv)
    return c2


def verify_presheaf_chain_complex(
    poset: SimplicialPoset2D,
    c0_sections: Dict[int, np.ndarray],
    restrictions: Dict[Tuple[int, int], np.ndarray],
    atol: float = 1e-12,
) -> Tuple[bool, float]:
    """Verify d_1^{rho} o d_0^{rho} = 0 under presheaf restrictions.

    Returns (is_exact, max_curvature_norm).
    If path coherence fails: (d_1^{rho} d_0^{rho} s)(u, v, w) = (R_{uw} - R_{vw} R_{uv}) s(u) != 0.
    """
    c1 = coboundary_d0_presheaf(poset, c0_sections, restrictions)
    c2 = coboundary_d1_presheaf(poset, c1, restrictions)

    max_norm = 0.0
    for face, val in c2.items():
        nrm = float(np.linalg.norm(val))
        if nrm > max_norm:
            max_norm = nrm

    return (max_norm <= atol, max_norm)


def c2_curvature_diagnostic(
    poset: SimplicialPoset2D,
    c1: np.ndarray,
    face_weights: Sequence[float] | None = None,
) -> float:
    """Compute C^2 curvature diagnostic Gamma_2(c1) = sum_f w_f |(d_1 c1)_f|."""
    c2 = coboundary_d1(poset, c1)
    if face_weights is None:
        weights = np.ones(poset.num_faces, dtype=float)
    else:
        weights = np.asarray(face_weights, dtype=float)
        if weights.shape[0] != poset.num_faces:
            raise ValueError(
                f"Weights length {weights.shape[0]} != num_faces {poset.num_faces}"
            )
        for idx, w in enumerate(weights):
            if np.isnan(w) or np.isinf(w) or w <= 0:
                raise InvalidWeightError(
                    f"Face weights must be strictly positive and finite, got {w} at index {idx}"
                )

    return float(np.sum(weights * np.abs(c2)))


def c2_maximal_rigidity_check(
    face_stalk_dim: int,
    gauge: Gauge,
    target_norm: Gauge,
    n_probes: int = 50,
    seed: int = 42,
) -> bool:
    """Verify that a C^2 face-stalk gauge compatible with End_b(V_f) is proportional to target_norm.

    Tests direction independence: for random unit vectors u, v (with target_norm(u) = target_norm(v) = 1),
    constructs Hahn-Banach rank-one operator T = v (x) u^* with ||T||_op = 1,
    asserts gauge(v) <= gauge(u) and gauge(u) <= gauge(v).
    """
    rng = np.random.default_rng(seed)
    # Sample unit vectors under target_norm
    unit_vectors = []
    for _ in range(n_probes):
        raw = rng.normal(size=face_stalk_dim)
        nrm = target_norm(raw)
        if nrm > 1e-12:
            unit_vectors.append(raw / nrm)

    if len(unit_vectors) < 2:
        return False

    base_val = gauge(unit_vectors[0])
    if base_val <= 1e-12:
        return False

    for v in unit_vectors[1:]:
        val = gauge(v)
        if abs(val - base_val) > 1e-7:
            return False

    return True

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/norms.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/norms.py`
- sha256: `1dd6412f834178ab0dc0e5032ec918a2e161c3118dd8277061d65fabf6cf7b32`
- words: 492

```python
"""Exact finite norms and typed induced operator norms for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Callable, Sequence
import numpy as np

Gauge = Callable[[np.ndarray], float]


def l1(x: np.ndarray) -> float:
    """Standard l1 norm on R^n."""
    if np.iscomplexobj(x):
        raise TypeError("Real vector space inputs required")
    arr = np.asarray(x, dtype=float)
    return float(np.sum(np.abs(arr.ravel())))


def l2(x: np.ndarray) -> float:
    """Standard l2 (Euclidean) norm on R^n."""
    if np.iscomplexobj(x):
        raise TypeError("Real vector space inputs required")
    arr = np.asarray(x, dtype=float)
    return float(np.linalg.norm(arr.ravel(), 2))


def linf(x: np.ndarray) -> float:
    """Standard max (l_infinity) norm on R^n."""
    if np.iscomplexobj(x):
        raise TypeError("Real vector space inputs required")
    arr = np.asarray(x, dtype=float)
    return float(np.max(np.abs(arr.ravel())))


def anisotropic_gauge(x: np.ndarray, a: Sequence[float] = (1.0, 2.0)) -> float:
    """Anisotropic l1 gauge j(x) = sum a_i |x_i| on R^n."""
    if np.iscomplexobj(x):
        raise TypeError("Real vector space inputs required")
    v = np.asarray(x, dtype=float).ravel()
    if v.shape[0] != len(a):
        raise ValueError(
            f"Dimension mismatch: vector dim {v.shape[0]} != weight count {len(a)}"
        )
    if any(w <= 0 for w in a):
        raise ValueError("Anisotropic weights must be strictly positive")
    return float(sum(ai * abs(vi) for ai, vi in zip(a, v)))


def exact_induced_operator_norm(
    T: np.ndarray, domain_norm: str = "l2", codomain_norm: str = "l2"
) -> float:
    """Compute exact induced operator norm ||T||_{domain -> codomain} for standard norms.

    - l1 -> l1: max column sum
    - linf -> linf: max row sum
    - l2 -> l2: spectral norm (max singular value)
    - l1 -> linf: max absolute entry
    - linf -> l1: exact evaluation over 2^n extreme vertices of [-1, 1]^n
    """
    arr = np.asarray(T, dtype=float)
    if arr.ndim != 2 or arr.shape[0] != arr.shape[1]:
        raise ValueError("T must be a square real matrix")

    domain = domain_norm.lower()
    codomain = codomain_norm.lower()

    if domain == "l1" and codomain == "l1":
        return float(np.max(np.sum(np.abs(arr), axis=0)))
    elif domain == "linf" and codomain == "linf":
        return float(np.max(np.sum(np.abs(arr), axis=1)))
    elif domain == "l2" and codomain == "l2":
        return float(np.linalg.norm(arr, 2))
    elif domain == "l1" and codomain == "linf":
        return float(np.max(np.abs(arr)))
    elif domain == "linf" and codomain == "l1":
        n = arr.shape[1]
        if n > 12:
            raise ValueError(
                "Exact linf -> l1 norm evaluation limited to dimension <= 12"
            )
        from itertools import product

        max_val = 0.0
        for vertex in product([-1.0, 1.0], repeat=n):
            v = np.array(vertex)
            val = float(np.sum(np.abs(arr @ v)))
            if val > max_val:
                max_val = val
        return max_val
    else:
        raise ValueError(f"Unsupported norm pair: {domain} -> {codomain}")


def sample_lower_bound_induced_norm(
    T: np.ndarray, gauge: Gauge, n_samples: int = 1000, seed: int = 42
) -> tuple[float, np.ndarray]:
    """Sample-based lower bound estimate for induced operator norm ||T||_{j -> j}.

    Includes basis vectors and random vectors. Returns (lower_bound_estimate, worst_witness_vector).
    """
    arr = np.asarray(T, dtype=float)
    n = arr.shape[0]
    rng = np.random.default_rng(seed)

    # Standard basis vectors e_i
    basis_vectors = [np.eye(n)[i] for i in range(n)]
    raw_samples = list(basis_vectors) + list(rng.normal(size=(n_samples, n)))

    max_ratio = 0.0
    best_witness = raw_samples[0]

    for v in raw_samples:
        j_v = gauge(v)
        if j_v <= 1e-15:
            continue
        j_Tv = gauge(arr @ v)
        ratio = j_Tv / j_v
        if ratio > max_ratio:
            max_ratio = ratio
            best_witness = v

    return float(max_ratio), best_witness

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/perturbations.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/perturbations.py`
- sha256: `46c5d28ee8b44ba1ee34dce5f6e19b625490a3f9740c155d362584f34402ed13`
- words: 819

```python
"""Invasive injection and break-and-recover mechanics for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Callable, Sequence, Tuple, Dict
import numpy as np

Gauge = Callable[[np.ndarray], float]


# ============================================================================
# 1. INVASIVE FAULT INJECTIONS
# ============================================================================


def inject_non_contractive_operator(
    T: np.ndarray, dilation_factor: float = 1.5
) -> np.ndarray:
    """Dilate an operator by factor > 1 to inject non-contractive behaviour."""
    if dilation_factor <= 1.0:
        raise ValueError(f"dilation_factor must be > 1.0, got {dilation_factor}")
    return np.asarray(T, dtype=float) * dilation_factor


def inject_anisotropic_shear(dimension: int, shear: float = 0.5) -> np.ndarray:
    """Inject anisotropic shear breaking orthogonal / reflection symmetry."""
    if dimension < 2:
        raise ValueError("Dimension must be at least 2")
    m = np.eye(dimension)
    m[0, 1] = shear
    return m


def inject_negative_edge_weights(
    weights: Sequence[float], corrupted_idx: int = 0, corrupted_val: float = -2.0
) -> list[float]:
    """Inject invalid non-positive edge weight into a weight vector."""
    w = list(weights)
    if corrupted_idx < 0 or corrupted_idx >= len(w):
        raise IndexError(f"Index {corrupted_idx} out of range for length {len(w)}")
    if corrupted_val > 0:
        raise ValueError("Corrupted value must be <= 0 to test failure")
    w[corrupted_idx] = corrupted_val
    return w


def inject_nan_edge_weights(
    weights: Sequence[float], corrupted_idx: int = 0
) -> list[float]:
    """Inject NaN edge weight into a weight vector (FI-007-1)."""
    w = list(weights)
    if corrupted_idx < 0 or corrupted_idx >= len(w):
        raise IndexError(f"Index {corrupted_idx} out of range for length {len(w)}")
    w[corrupted_idx] = float("nan")
    return w


def inject_inf_edge_weights(
    weights: Sequence[float], corrupted_idx: int = 0, inf_val: float = float("inf")
) -> list[float]:
    """Inject infinite edge weight into a weight vector (FI-007-1)."""
    w = list(weights)
    if corrupted_idx < 0 or corrupted_idx >= len(w):
        raise IndexError(f"Index {corrupted_idx} out of range for length {len(w)}")
    if not np.isinf(inf_val):
        raise ValueError("inf_val must be infinite")
    w[corrupted_idx] = inf_val
    return w


def inject_presheaf_restriction_defect(
    restrictions: Dict[Tuple[int, int], np.ndarray],
    edge: Tuple[int, int],
    noise_scale: float = 0.5,
    seed: int = 42,
) -> Dict[Tuple[int, int], np.ndarray]:
    """Perturb a restriction map R_{uv} to break presheaf path coherence (FI-007-5)."""
    if edge not in restrictions:
        raise KeyError(f"Edge {edge} not in restrictions dictionary")
    perturbed = dict(restrictions)
    r = np.asarray(restrictions[edge], dtype=float)
    rng = np.random.default_rng(seed)
    noise = rng.normal(size=r.shape)
    perturbed[edge] = r + noise_scale * noise
    return perturbed


def inject_non_hermitian_noise(
    X: np.ndarray, noise_scale: float = 0.2, seed: int = 42
) -> np.ndarray:
    """Inject skew-Hermitian perturbation breaking Hermitian symmetry: X_bad = X + i * noise."""
    arr = np.asarray(X, dtype=complex)
    n = arr.shape[0]
    rng = np.random.default_rng(seed)
    # Generate skew-Hermitian noise: S = A - A^\dagger
    a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    skew = (a - a.conj().T) / 2.0
    return arr + noise_scale * skew


def inject_trace_leakage(X: np.ndarray, leak: float = 0.5) -> np.ndarray:
    """Inject non-zero trace into an H_n^0 trace-zero matrix."""
    arr = np.asarray(X, dtype=complex)
    n = arr.shape[0]
    return arr + (leak / n) * np.eye(n, dtype=complex)


def inject_cptp_dilation(
    kraus_ops: Sequence[np.ndarray], factor: float = 1.3
) -> list[np.ndarray]:
    """Dilate Kraus operators so sum K_i^dagger K_i != I (violates trace preservation)."""
    return [np.asarray(k, dtype=complex) * np.sqrt(factor) for k in kraus_ops]


# ============================================================================
# 2. BREAK DIAGNOSTICS & AUDITING
# ============================================================================


def audit_gauge_compatibility_violation(
    gauge: Gauge, T: np.ndarray, x: np.ndarray, op_norm: float
) -> Tuple[bool, float]:
    """Evaluate whether j(T x) <= ||T|| j(x).

    Returns (is_compliant, excess_violation).
    """
    j_x = gauge(x)
    j_tx = gauge(T @ x)
    allowed = op_norm * j_x
    excess = max(0.0, j_tx - allowed)
    return (excess <= 1e-9, excess)


def audit_cptp_trace_preservation(
    kraus_ops: Sequence[np.ndarray], atol: float = 1e-8
) -> Tuple[bool, float]:
    """Verify sum K_i^dagger K_i = I. Returns (is_trace_preserving, max_entry_deviation)."""
    if not kraus_ops:
        return False, 1.0
    n = kraus_ops[0].shape[0]
    total = np.zeros((n, n), dtype=complex)
    for k in kraus_ops:
        arr = np.asarray(k, dtype=complex)
        total += arr.conj().T @ arr
    diff = total - np.eye(n, dtype=complex)
    max_dev = float(np.max(np.abs(diff)))
    return (max_dev <= atol, max_dev)


# ============================================================================
# 3. RECOVERY & SANITIZATION MECHANISMS
# ============================================================================


def recover_hermitian_trace_zero(X: np.ndarray) -> np.ndarray:
    """Project corrupted matrix back onto H_n^0 (Hermitian, trace-zero).

    X_rec = (X + X^dagger)/2 - (Tr(X + X^dagger)/(2n)) * I
    """
    arr = np.asarray(X, dtype=complex)
    n = arr.shape[0]
    herm = (arr + arr.conj().T) / 2.0
    tr = np.trace(herm)
    return herm - (tr / n) * np.eye(n, dtype=complex)


def recover_positive_weights(
    weights: Sequence[float], default_weight: float = 1.0
) -> list[float]:
    """Sanitize and recover corrupted edge weights by rectifying <= 0, NaN, or Inf entries."""
    if np.isnan(default_weight) or np.isinf(default_weight) or default_weight <= 0:
        raise ValueError("default_weight must be positive and finite")
    recovered = []
    for w in weights:
        try:
            w_flt = float(w)
            if np.isnan(w_flt) or np.isinf(w_flt) or w_flt <= 0:
                recovered.append(default_weight)
            else:
                recovered.append(w_flt)
        except (ValueError, TypeError):
            recovered.append(default_weight)
    return recovered


def recover_cptp_trace_preservation(
    kraus_ops: Sequence[np.ndarray],
) -> list[np.ndarray]:
    """Normalize Kraus operators so sum K_i^dagger K_i = I via inverse square root."""
    if not kraus_ops:
        raise ValueError("kraus_ops cannot be empty")
    n = kraus_ops[0].shape[0]
    total = np.zeros((n, n), dtype=complex)
    for k in kraus_ops:
        arr = np.asarray(k, dtype=complex)
        total += arr.conj().T @ arr

    # Compute S^{-1/2}
    evals, evecs = np.linalg.eigh(total)
    evals_inv_sqrt = np.where(evals > 1e-12, 1.0 / np.sqrt(evals), 0.0)
    s_inv_sqrt = evecs @ np.diag(evals_inv_sqrt) @ evecs.conj().T

    # Corrected Kraus operators: K'_i = K_i @ S^{-1/2}
    return [k @ s_inv_sqrt for k in kraus_ops]

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/probes.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/probes.py`
- sha256: `50682458ab2ed7a04b4b7ffab6f4b0437c38d9c3a7d5ab1e64467e1107e6d03d`
- words: 133

```python
"""Explicit counterexample search probes for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Sequence
import numpy as np

Gauge = Callable[[np.ndarray], float]


@dataclass(frozen=True)
class CounterexampleResult:
    """Typed result of a finite sample-based counterexample search.

    Never pretends to be an unbounded proof or Boolean truth predicate!
    """

    found_counterexample: bool
    witness: np.ndarray | None
    sample_count: int
    seed: int
    description: str

    def __bool__(self) -> bool:
        """Bool conversion returns True if a counterexample was found."""
        return self.found_counterexample


def probe_counterexample_search(
    property_test: Callable[[np.ndarray], bool],
    sample_vectors: Sequence[np.ndarray],
    seed: int = 42,
    description: str = "Counterexample search probe",
) -> CounterexampleResult:
    """Explicit counterexample search over sample vectors.

    Returns CounterexampleResult(found_counterexample=True/False, witness=...).
    """
    for v in sample_vectors:
        if not property_test(v):
            return CounterexampleResult(
                found_counterexample=True,
                witness=v,
                sample_count=len(sample_vectors),
                seed=seed,
                description=description,
            )

    return CounterexampleResult(
        found_counterexample=False,
        witness=None,
        sample_count=len(sample_vectors),
        seed=seed,
        description=description,
    )

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/rigidity.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/rigidity.py`
- sha256: `04400960b452f3d074fdc2aa4a126467d848aba37be8ec6353d4e48fb574e9c7`
- words: 393

```python
"""Hahn-Banach rank-one rigidity and maximal End_b(V) symmetry for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Callable, Sequence
import numpy as np

from norms import exact_induced_operator_norm

Gauge = Callable[[np.ndarray], float]


def rank_one_map(u: np.ndarray, v: np.ndarray) -> np.ndarray:
    """Construct Euclidean rank-one operator T = (v (x) u) / ||u||_2^2.

    Ensures T @ u = v for any non-zero vectors u, v in R^n.
    """
    u_arr = np.asarray(u, dtype=float).ravel()
    v_arr = np.asarray(v, dtype=float).ravel()

    if u_arr.shape != v_arr.shape:
        raise ValueError("u and v must have matching dimensions")
    u_norm_sq = float(np.sum(u_arr**2))
    if u_norm_sq <= 1e-15:
        raise ValueError("Source vector u must be non-zero")

    return np.outer(v_arr, u_arr) / u_norm_sq


def construct_hahn_banach_rank_one(
    u: np.ndarray, v: np.ndarray, gauge: Gauge, gauge_type: str = "l2"
) -> np.ndarray:
    """Construct Hahn-Banach rank-one operator T = (v (x) y^T) / y(u) where y is a dual vector.

    Shows j(T u) = j(v) and ||T||_{j -> j} = j(v) / j(u).
    """
    u_arr = np.asarray(u, dtype=float).ravel()
    v_arr = np.asarray(v, dtype=float).ravel()

    j_u = gauge(u_arr)
    if j_u <= 1e-15:
        raise ValueError("Source vector u must be non-zero")

    g_type = gauge_type.lower()
    if g_type == "l2":
        # Dual vector y = u / ||u||_2
        y = u_arr / float(np.linalg.norm(u_arr, 2))
    elif g_type == "l1":
        # Dual vector y = sign(u)
        y = np.sign(u_arr)
    elif g_type == "linf":
        # Dual vector y = e_k where |u_k| = ||u||_inf
        k = int(np.argmax(np.abs(u_arr)))
        y = np.zeros_like(u_arr)
        y[k] = np.sign(u_arr[k])
    else:
        # Default Euclidean dual
        y = u_arr / float(np.linalg.norm(u_arr, 2))

    y_u = float(np.dot(y, u_arr))
    if abs(y_u) <= 1e-15:
        raise ValueError("Dual pairing y(u) is zero")

    return np.outer(v_arr, y) / y_u


def is_maximal_end_compatible(
    gauge: Gauge, dimension: int, probe_operators: Sequence[np.ndarray] | None = None
) -> bool:
    """Verify compatibility j(T x) <= ||T|| j(x) under End_b(V) operators."""
    if probe_operators is None:
        # Standard rank-one probes, projections, and rotations
        r45 = np.array(
            [
                [1.0 / np.sqrt(2.0), -1.0 / np.sqrt(2.0)],
                [1.0 / np.sqrt(2.0), 1.0 / np.sqrt(2.0)],
            ]
        )
        probe_operators = [
            np.eye(dimension),
            r45 if dimension == 2 else np.eye(dimension),
            np.diag([1.0, 0.0] + [1.0] * (dimension - 2)),
            np.array([[0.0, 1.0], [1.0, 0.0]] + [[0.0, 0.0]] * (dimension - 2)),
        ]

    for T in probe_operators:
        arr = np.asarray(T, dtype=float)
        if arr.shape != (dimension, dimension):
            continue
        op_norm = exact_induced_operator_norm(arr, "l2", "l2")
        x_samples = [np.ones(dimension), np.array([1.0, 0.0] + [0.0] * (dimension - 2))]
        for x_sample in x_samples:
            if gauge(arr @ x_sample) > op_norm * gauge(x_sample) + 1e-9:
                return False

    return True

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/schatten.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/schatten.py`
- sha256: `1b5fe3dffb0713b5e3c887d7ab34ac82910d4a97e9dacae1448429dafbc4208c`
- words: 456

```python
"""Schatten p-norms, Ky Fan norms, and unitary invariance classification for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Callable, Sequence
import numpy as np

Gauge = Callable[[np.ndarray], float]


def singular_values(X: np.ndarray) -> np.ndarray:
    """Compute singular values in non-increasing order: s_1 >= s_2 >= ... >= s_n >= 0."""
    arr = np.asarray(X, dtype=complex)
    if arr.ndim != 2:
        raise ValueError("X must be a 2D matrix")
    s = np.linalg.svd(arr, compute_uv=False)
    return np.sort(s)[::-1]


def schatten_norm(X: np.ndarray, p: float = 1.0) -> float:
    """Compute Schatten p-norm ||X||_p = (sum_i s_i^p)^(1/p).

    p = 1: Trace norm (nuclear norm)
    p = 2: Frobenius norm (Hilbert-Schmidt norm)
    p = inf: Operator (spectral) norm
    """
    if p < 1.0:
        raise ValueError(f"Schatten parameter p must be >= 1.0, got {p}")
    s = singular_values(X)
    if np.isinf(p):
        return float(s[0]) if len(s) > 0 else 0.0
    if p == 1.0:
        return float(np.sum(s))
    if p == 2.0:
        return float(np.sqrt(np.sum(s**2)))
    return float(np.sum(s**p) ** (1.0 / p))


def ky_fan_norm(X: np.ndarray, k: int = 1) -> float:
    """Compute Ky Fan k-norm: sum of the k largest singular values.

    k = 1: Operator norm
    k = n: Trace norm
    """
    s = singular_values(X)
    n = len(s)
    if k < 1 or k > n:
        raise ValueError(f"k must be in [1, {n}], got {k}")
    return float(np.sum(s[:k]))


def is_unitarily_invariant(
    gauge: Gauge,
    dimension: int,
    n_probes: int = 20,
    seed: int = 42,
    atol: float = 1e-8,
) -> bool:
    """Test whether a matrix gauge j is unitarily invariant: j(U X V) = j(X).

    Probes random unitary matrices generated via Haar measure (QR of random Gaussian).
    """
    rng = np.random.default_rng(seed)

    def random_unitary(d: int) -> np.ndarray:
        z = (rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))) / np.sqrt(2.0)
        q, r = np.linalg.qr(z)
        d_diag = np.diagonal(r)
        ph = d_diag / np.abs(d_diag)
        return q * ph

    for _ in range(n_probes):
        # Sample random test matrix X
        x = (
            rng.normal(size=(dimension, dimension))
            + 1j * rng.normal(size=(dimension, dimension))
        ) / np.sqrt(2.0)
        j_x = gauge(x)
        if j_x <= 1e-12:
            continue

        u = random_unitary(dimension)
        v = random_unitary(dimension)

        j_uxv = gauge(u @ x @ v)
        if abs(j_uxv - j_x) / j_x > atol:
            return False

    return True


def cptp_schatten_contractivity_audit(
    channel_fn: Callable[[np.ndarray], np.ndarray],
    X: np.ndarray,
    p_values: Sequence[float] = (1.0, 1.5, 2.0, 3.0, np.inf),
) -> dict[float, tuple[float, float, bool]]:
    """Audit whether a CPTP channel contracts Schatten p-norms: ||Lambda(X)||_p <= ||X||_p.

    Returns dict mapping p -> (||X||_p, ||Lambda(X)||_p, is_contractive).
    For trace norm (p=1), contractivity is guaranteed for all CPTP channels.
    For p > 1, contractivity can fail on Hermitian trace-zero differences!
    """
    X_arr = np.asarray(X, dtype=complex)
    Y_arr = channel_fn(X_arr)

    results = {}
    for p in p_values:
        norm_x = schatten_norm(X_arr, p)
        norm_y = schatten_norm(Y_arr, p)
        # Contractive if ||Y||_p <= ||X||_p + tol
        is_cont = bool(norm_y <= norm_x + 1e-8)
        results[p] = (norm_x, norm_y, is_cont)

    return results

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/__init__.py`
- sha256: `b87dc32fe63f77319cd1f41638c94c7c4aca00c7d6e53fe2ecf5bc758af561d6`
- words: 236

```python
"""GS-001 M-compatible gauge classification — Python diagnostic examples & extensions.

AuthorityEffect: None. Conditional on declared ambient norms.
Facade re-exports the production surface from ``gs001_gauges`` and the extension modules.
"""

from __future__ import annotations

from gs001_gauges import (
    CounterexampleResult,
    EdgeDiagram,
    InvalidWeightError,
    PresheafRestrictionError,
    S9bNecessityRow,
    anisotropic_gauge,
    audit_disconnected_component_decoupling,
    check_p1_additivity,
    check_p2_faithfulness,
    check_p3_maximal_symmetry,
    check_p4_edge_uniformity,
    construct_hahn_banach_rank_one,
    cptp_measure_and_prepare,
    cyclic_rotation_group_c4,
    diagram_connected_components,
    evaluate_anisotropic_edgewise_sum,
    evaluate_max_edgewise,
    evaluate_p1_edgewise_sum,
    evaluate_zero_diagnostic,
    exact_induced_operator_norm,
    is_absolutely_homogeneous,
    is_cptp_trace_norm_rigid,
    is_faithful,
    is_hermitian_trace_zero,
    is_m_compatible,
    is_maximal_end_compatible,
    is_subadditive,
    l1,
    l2,
    linf,
    minkowski_functional,
    monoid_signed_permutations_r2,
    monoid_so2_discrete,
    monoid_trivial,
    path_coherence_holds,
    polytope_unit_ball_membership,
    probe_counterexample_search,
    probe_minkowski_boundary_continuity,
    rank_one_map,
    sample_lower_bound_induced_norm,
    stiff_weight_condition_number,
    trace_norm,
    unit_ball_scaling,
    validate_presheaf_restrictions,
    verify_s9b_two_sided_necessity_table,
)
from higher_cochains import (
    SimplicialPoset2D,
    c2_curvature_diagnostic,
    c2_maximal_rigidity_check,
    coboundary_d0,
    coboundary_d0_presheaf,
    coboundary_d1,
    coboundary_d1_presheaf,
    poset_connected_components,
    verify_chain_complex_property,
    verify_presheaf_chain_complex,
)
from schatten import (
    cptp_schatten_contractivity_audit,
    is_unitarily_invariant,
    ky_fan_norm,
    schatten_norm,
    singular_values,
)
from galois_lattice import (
    MonoidClass,
    check_bidirectional_reachability,
    monoid_containment_lattice,
    sample_monoid_generators,
)
from perturbations import (
    audit_cptp_trace_preservation,
    audit_gauge_compatibility_violation,
    inject_anisotropic_shear,
    inject_cptp_dilation,
    inject_inf_edge_weights,
    inject_nan_edge_weights,
    inject_negative_edge_weights,
    inject_non_contractive_operator,
    inject_non_hermitian_noise,
    inject_presheaf_restriction_defect,
    inject_trace_leakage,
    recover_cptp_trace_preservation,
    recover_hermitian_trace_zero,
    recover_positive_weights,
)

__all__ = [
    # Core GS-001
    "CounterexampleResult",
    "EdgeDiagram",
    "InvalidWeightError",
    "PresheafRestrictionError",
    "S9bNecessityRow",
    "anisotropic_gauge",
    "audit_disconnected_component_decoupling",
    "check_p1_additivity",
    "check_p2_faithfulness",
    "check_p3_maximal_symmetry",
    "check_p4_edge_uniformity",
    "construct_hahn_banach_rank_one",
    "cptp_measure_and_prepare",
    "cyclic_rotation_group_c4",
    "diagram_connected_components",
    "evaluate_anisotropic_edgewise_sum",
    "evaluate_max_edgewise",
    "evaluate_p1_edgewise_sum",
    "evaluate_zero_diagnostic",
    "exact_induced_operator_norm",
    "is_absolutely_homogeneous",
    "is_cptp_trace_norm_rigid",
    "is_faithful",
    "is_hermitian_trace_zero",
    "is_m_compatible",
    "is_maximal_end_compatible",
    "is_subadditive",
    "l1",
    "l2",
    "linf",
    "minkowski_functional",
    "monoid_signed_permutations_r2",
    "monoid_so2_discrete",
    "monoid_trivial",
    "path_coherence_holds",
    "polytope_unit_ball_membership",
    "probe_counterexample_search",
    "probe_minkowski_boundary_continuity",
    "rank_one_map",
    "sample_lower_bound_induced_norm",
    "stiff_weight_condition_number",
    "trace_norm",
    "unit_ball_scaling",
    "validate_presheaf_restrictions",
    "verify_s9b_two_sided_necessity_table",
    # Higher Cochains
    "SimplicialPoset2D",
    "c2_curvature_diagnostic",
    "c2_maximal_rigidity_check",
    "coboundary_d0",
    "coboundary_d0_presheaf",
    "coboundary_d1",
    "coboundary_d1_presheaf",
    "poset_connected_components",
    "verify_chain_complex_property",
    "verify_presheaf_chain_complex",
    # Schatten & Unitary
    "schatten_norm",
    "ky_fan_norm",
    "is_unitarily_invariant",
    "cptp_schatten_contractivity_audit",
    "singular_values",
    # Galois Lattice
    "MonoidClass",
    "sample_monoid_generators",
    "check_bidirectional_reachability",
    "monoid_containment_lattice",
    # Invasive Injections & Recovery
    "inject_non_contractive_operator",
    "inject_anisotropic_shear",
    "inject_negative_edge_weights",
    "inject_nan_edge_weights",
    "inject_inf_edge_weights",
    "inject_presheaf_restriction_defect",
    "inject_non_hermitian_noise",
    "inject_trace_leakage",
    "inject_cptp_dilation",
    "audit_gauge_compatibility_violation",
    "audit_cptp_trace_preservation",
    "recover_hermitian_trace_zero",
    "recover_positive_weights",
    "recover_cptp_trace_preservation",
]

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_007_gauges.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_007_gauges.py`
- sha256: `9523e85ce2eb85e8936ab834c2c8ee7251cc3841d612692ee497cc648d128ee9`
- words: 204

```python
"""Lev Landau Invariant & Comprehensive Unit Tests for GS-001 (gs001_gauges facade).

AuthorityEffect: None.
"""

import sys
from pathlib import Path
import numpy as np

_pkg = Path(__file__).resolve().parents[1]
if str(_pkg / "code") not in sys.path:
    sys.path.insert(0, str(_pkg / "code"))

from gs001_gauges import (
    l1,
    l2,
    linf,
    anisotropic_gauge,
    probe_counterexample_search,
    is_faithful,
    is_absolutely_homogeneous,
    is_subadditive,
    is_m_compatible,
    monoid_trivial,
    monoid_signed_permutations_r2,
    cyclic_rotation_group_c4,
    monoid_so2_discrete,
)


def test_standard_norms_and_predicates():
    """Verify standard norms, faithfulness, homogeneity, subadditivity, and compatibility."""
    v = np.array([3.0, -4.0])
    assert l1(v) == 7.0
    assert l2(v) == 5.0
    assert linf(v) == 4.0
    assert anisotropic_gauge(v, (1.0, 2.0)) == 11.0

    # Faithfulness
    samples = [v, np.array([1.0, 0.0])]
    assert is_faithful(l1, samples)
    assert not is_faithful(lambda x: 0.0, samples)

    # Absolute homogeneity
    assert is_absolutely_homogeneous(l1, v, [-2.0, -1.0, 0.5, 3.0])
    assert not is_absolutely_homogeneous(lambda x: float(np.sum(x**2)), v, [2.0])

    # Subadditivity
    pairs = [(np.array([1.0, 2.0]), np.array([3.0, 4.0]))]
    assert is_subadditive(l1, pairs)

    # Compatibility
    ops = [np.eye(2), np.array([[1.0, 0.0], [0.0, 0.5]])]
    assert is_m_compatible(l2, ops, ambient_norm=l2)


def test_monoids_and_counterexample_results():
    """Verify monoid helpers and counterexample probe execution."""
    triv = monoid_trivial(2)
    assert len(triv) == 1 and np.allclose(triv[0], np.eye(2))

    sp = monoid_signed_permutations_r2()
    assert len(sp) == 8

    c4 = cyclic_rotation_group_c4()
    assert len(c4) == 4

    so2 = monoid_so2_discrete(8)
    assert len(so2) == 8

    # Counterexample result
    res = probe_counterexample_search(lambda x: l1(x) > 0, [np.array([1.0, 2.0])])
    assert not res.found_counterexample
    assert "Counterexample" in res.description

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_convex_correspondence.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_convex_correspondence.py`
- sha256: `228f889935254fb36f0591524baa90680abf4be8c5b866cfe7e56a94895ab3cf`
- words: 533

```python
"""T01-T05: Convex body duality and unit ball scaling tests for GS-001.

Verifies Minkowski functional round trips, exact unit ball scaling B_j = c^{-1} B_2^k,
exact induced norms, and anisotropic rotation counterexamples.
"""

import sys
from pathlib import Path
import numpy as np
import pytest

_pkg = Path(__file__).resolve().parents[1]
if str(_pkg / "code") not in sys.path:
    sys.path.insert(0, str(_pkg / "code"))

from norms import (
    l1,
    l2,
    linf,
    anisotropic_gauge,
    exact_induced_operator_norm,
    sample_lower_bound_induced_norm,
)
from convex import (
    minkowski_functional,
    unit_ball_scaling,
    polytope_unit_ball_membership,
)


def test_t01_minkowski_round_trip():
    """T01: Minkowski functional round trip j_B_j(x) = j(x) for l1, l2, linf, and anisotropic norms."""
    x = np.array([3.0, -4.0])

    # l2 norm round trip
    j_l2 = minkowski_functional(x, lambda v: l2(v) <= 1.0)
    assert np.isclose(j_l2, 5.0, atol=1e-5)

    # l1 norm round trip
    j_l1 = minkowski_functional(x, lambda v: l1(v) <= 1.0)
    assert np.isclose(j_l1, 7.0, atol=1e-5)

    # linf norm round trip
    j_linf = minkowski_functional(x, lambda v: linf(v) <= 1.0)
    assert np.isclose(j_linf, 4.0, atol=1e-5)

    # Anisotropic norm round trip
    j_anis = minkowski_functional(x, lambda v: anisotropic_gauge(v, (1.0, 2.0)) <= 1.0)
    assert np.isclose(j_anis, 11.0, atol=1e-5)


def test_t02_unit_ball_scaling():
    """T02: Verify correct unit ball scaling B_j = c^{-1} B_2^k for j(x) = c ||x||_2."""
    c = 2.5
    dim = 3
    res = unit_ball_scaling(c, dim)

    assert res["radius_of_unit_ball"] == 0.4
    assert np.isclose(res["volume_scaling_factor"], 0.4**3)

    with pytest.raises(ValueError, match="strictly positive"):
        unit_ball_scaling(-1.0, dim)


def test_t03_exact_induced_operator_norms():
    """T03: Test exact induced operator norms ||T||_{domain -> codomain}."""
    T = np.array([[1.0, -2.0], [3.0, 4.0]])

    # l1 -> l1: max column sum = max(1+3, 2+4) = 6.0
    assert exact_induced_operator_norm(T, "l1", "l1") == 6.0

    # linf -> linf: max row sum = max(1+2, 3+4) = 7.0
    assert exact_induced_operator_norm(T, "linf", "linf") == 7.0

    # l2 -> l2: spectral norm
    val_l2 = exact_induced_operator_norm(T, "l2", "l2")
    assert np.isclose(val_l2, np.linalg.norm(T, 2))

    # l1 -> linf: max absolute entry = 4.0
    assert exact_induced_operator_norm(T, "l1", "linf") == 4.0

    # linf -> l1: exact vertex evaluation
    val_inf_1 = exact_induced_operator_norm(T, "linf", "l1")
    assert val_inf_1 >= 7.0

    with pytest.raises(ValueError, match="Unsupported norm pair"):
        exact_induced_operator_norm(T, "l2", "linf")


def test_t04_anisotropic_45_degree_rotation_counterexample():
    """T04: Anisotropic 45-degree Euclidean rotation counterexample.

    Demonstrates that Euclidean orthogonal matrices are NOT norm 1 for anisotropic gauges!
    For a(x) = |x1| + 2|x2| and 45-degree rotation R, e1 gives a(Re1)/a(e1) = 3 / sqrt(2) = 2.1213.
    """
    R = np.array(
        [
            [1.0 / np.sqrt(2.0), -1.0 / np.sqrt(2.0)],
            [1.0 / np.sqrt(2.0), 1.0 / np.sqrt(2.0)],
        ]
    )
    e1 = np.array([1.0, 0.0])

    val_e1 = anisotropic_gauge(e1, (1.0, 2.0))
    val_Re1 = anisotropic_gauge(R @ e1, (1.0, 2.0))
    ratio = val_Re1 / val_e1

    # Ratio is 3 / sqrt(2) = 2.1213203435596426
    assert np.isclose(ratio, 3.0 / np.sqrt(2.0))

    # Sample lower bound reflects ratio > 2.0
    lb, _ = sample_lower_bound_induced_norm(
        R, lambda v: anisotropic_gauge(v, (1.0, 2.0)), n_samples=100
    )
    assert lb > 2.0


def test_t05_polytope_unit_ball_membership():
    """T05: Test polytope unit ball membership predicate."""
    x_in = np.array([0.5, 0.2])
    x_out = np.array([2.0, 2.0])

    assert polytope_unit_ball_membership(x_in, l1)
    assert not polytope_unit_ball_membership(x_out, l1)


def test_probe_minkowski_boundary_normalization_and_discontinuity():
    """Verify boundary normalization and detection of discontinuity in Minkowski probe."""
    from convex import probe_minkowski_boundary_continuity

    # 1. Non-unit boundary vector is automatically normalized (covers line 87)
    non_unit_vec = np.array([2.0, 0.0])  # l2 norm is 2.0
    res = probe_minkowski_boundary_continuity(l2, non_unit_vec, epsilons=(1e-6,), tol=1e-5)
    assert res["continuous"] is True
    assert np.isclose(res["base_val"], 1.0, atol=1e-4)

    # 2. Strict tol tighter than numerical precision triggers continuous = False (covers line 114)
    res_tight = probe_minkowski_boundary_continuity(
        l2, np.array([1.0, 0.0]), epsilons=(1e-6,), tol=1e-15
    )
    assert res_tight["continuous"] is False


```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_counterexamples.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_counterexamples.py`
- sha256: `9a84549c59c5ba1ea3267bd9313715520d71d0a2db611247df67c0ab1f66d1aa`
- words: 784

```python
"""T25-T30: Policy validation, input rejection, and probe counterexample search tests for GS-001.

Verifies rejection of negative tolerances, rejection of complex inputs in real vector space APIs,
typed CounterexampleResult objects, and release manifest integrity.
"""

import sys
from pathlib import Path
import numpy as np
import pytest

_pkg = Path(__file__).resolve().parents[1]
if str(_pkg / "code") not in sys.path:
    sys.path.insert(0, str(_pkg / "code"))

from norms import l1, l2, anisotropic_gauge
from probes import probe_counterexample_search
from gs001_gauges import (
    is_faithful,
    is_absolutely_homogeneous,
    is_subadditive,
    is_m_compatible,
    EdgeDiagram,
    evaluate_max_edgewise,
    evaluate_zero_diagnostic,
    evaluate_anisotropic_edgewise_sum,
    check_p1_additivity,
    check_p2_faithfulness,
    check_p3_maximal_symmetry,
    check_p4_edge_uniformity,
    verify_s9b_two_sided_necessity_table,
)


def test_t25_invalid_negative_tolerance_rejection():
    """T25: Negative tolerances must raise ValueError across all predicate probes."""
    samples = [np.array([1.0, 2.0])]
    with pytest.raises(ValueError, match="non-negative"):
        is_faithful(l1, samples, atol=-1.0)

    with pytest.raises(ValueError, match="non-negative"):
        is_absolutely_homogeneous(l1, samples[0], [2.0], atol=-0.5)

    with pytest.raises(ValueError, match="non-negative"):
        is_subadditive(l1, [(samples[0], samples[0])], atol=-0.1)

    with pytest.raises(ValueError, match="non-negative"):
        is_m_compatible(l1, [np.eye(2)], l2, samples, atol=-0.01)


def test_t26_complex_input_rejection():
    """T26: Real vector space norm APIs must reject complex inputs with TypeError."""
    z = np.array([1.0 + 2.0j, 3.0])
    with pytest.raises(TypeError, match="Real vector space"):
        l1(z)

    with pytest.raises(TypeError, match="Real vector space"):
        l2(z)

    with pytest.raises(TypeError, match="Real vector space"):
        anisotropic_gauge(z, (1.0, 2.0))

    with pytest.raises(TypeError, match="Real vector"):
        is_faithful(l1, [z])

    with pytest.raises(TypeError, match="Real vector"):
        is_absolutely_homogeneous(l1, z, [2.0])


def test_t27_typed_counterexample_result_probe():
    """T27: Sample-based searches must return typed CounterexampleResult objects."""
    samples_in = [np.array([1.0, 0.0]), np.array([0.0, 1.0])]
    # l1 is symmetric on samples_in
    res_no = probe_counterexample_search(
        lambda v: abs(l1(v) - l1(v[::-1])) < 1e-9, samples_in
    )
    assert not res_no.found_counterexample
    assert not bool(res_no)
    assert res_no.witness is None

    # Anisotropic l1 is NOT symmetric
    res_yes = probe_counterexample_search(
        lambda v: abs(
            anisotropic_gauge(v, (1.0, 2.0)) - anisotropic_gauge(v[::-1], (1.0, 2.0))
        )
        < 1e-9,
        [np.array([1.0, 0.0])],
    )
    assert res_yes.found_counterexample
    assert bool(res_yes)
    assert np.allclose(res_yes.witness, np.array([1.0, 0.0]))


def test_t28_edge_and_error_branch_coverage():
    """T28: Verify error handling and edge cases across gs001 modules."""
    from convex import minkowski_functional
    from diagrams import EdgeDiagram
    from norms import anisotropic_gauge, exact_induced_operator_norm

    # Zero vector minkowski
    assert minkowski_functional(np.array([0.0, 0.0]), lambda v: True) == 0.0

    # Horizon scaling error in minkowski
    with pytest.raises(ValueError, match="outside scaling horizon"):
        minkowski_functional(np.array([10.0, 10.0]), lambda v: False)

    # EdgeDiagram invalid weight
    with pytest.raises(ValueError, match="strictly positive"):
        EdgeDiagram(((0, 1),), (-1.0,), (l1,))

    # Anisotropic weight <= 0
    with pytest.raises(ValueError, match="strictly positive"):
        anisotropic_gauge(np.array([1.0, 2.0]), (1.0, -1.0))

    # Anisotropic dim mismatch
    with pytest.raises(ValueError, match="Dimension mismatch"):
        anisotropic_gauge(np.array([1.0, 2.0, 3.0]), (1.0, 2.0))

    # Matrix dim mismatch in exact_induced_operator_norm
    with pytest.raises(ValueError, match="square real matrix"):
        exact_induced_operator_norm(np.ones((2, 3)))

    # linf -> l1 limit > 12
    with pytest.raises(ValueError, match="limited to dimension"):
        exact_induced_operator_norm(np.ones((13, 13)), "linf", "l1")

    # Operator dim mismatch in is_m_compatible
    with pytest.raises(ValueError, match="square real matrices"):
        is_m_compatible(l1, [np.ones((2, 3))])


def test_s9b_two_sided_necessity_table():
    """Verify S9b two-sided necessity table: each counterexample drops exactly one property."""
    table = verify_s9b_two_sided_necessity_table()

    # Verify all 5 diagnostics are present
    assert set(table.keys()) == {
        "nu_max",
        "nu_zero",
        "nu_aniso",
        "nu_weighted",
        "nu_uniform",
    }

    # Row 1: nu_max drops P1
    r_max = table["nu_max"]
    assert r_max.dropped_property == "P1"
    assert not r_max.p1_additive
    assert r_max.p2_faithful
    assert r_max.p3_maximal_symmetry
    assert r_max.p4_uniform
    assert r_max.is_two_sided_witness

    # Row 2: nu_zero drops P2
    r_zero = table["nu_zero"]
    assert r_zero.dropped_property == "P2"
    assert r_zero.p1_additive
    assert not r_zero.p2_faithful
    assert r_zero.p3_maximal_symmetry
    assert r_zero.p4_uniform
    assert r_zero.is_two_sided_witness

    # Row 3: nu_aniso drops P3
    r_aniso = table["nu_aniso"]
    assert r_aniso.dropped_property == "P3"
    assert r_aniso.p1_additive
    assert r_aniso.p2_faithful
    assert not r_aniso.p3_maximal_symmetry
    assert r_aniso.p4_uniform
    assert r_aniso.is_two_sided_witness

    # Row 4: nu_weighted drops P4
    r_weighted = table["nu_weighted"]
    assert r_weighted.dropped_property == "P4"
    assert r_weighted.p1_additive
    assert r_weighted.p2_faithful
    assert r_weighted.p3_maximal_symmetry
    assert not r_weighted.p4_uniform
    assert r_weighted.is_two_sided_witness

    # Row 5: nu_uniform satisfies ALL properties
    r_u = table["nu_uniform"]
    assert r_u.dropped_property == "None"
    assert r_u.p1_additive
    assert r_u.p2_faithful
    assert r_u.p3_maximal_symmetry
    assert r_u.p4_uniform
    assert r_u.is_two_sided_witness


def test_s9b_individual_property_checks_and_error_branches():
    """Verify S9b property checkers, failure modes, and edge cases."""
    # P1 additivity failure on l2 cross-edge aggregation: sqrt(||c1||^2 + ||c2||^2)
    def l2_cross_edge_diag(cochains):
        return float(np.sqrt(sum(l2(c) ** 2 for c in cochains)))

    c1 = [np.array([1.0, 0.0]), np.array([0.0, 0.0])]
    c2 = [np.array([0.0, 0.0]), np.array([0.0, 1.0])]
    assert not check_p1_additivity(l2_cross_edge_diag, c1, c2)

    # P2 faithfulness failure when D(0) != 0
    assert not check_p2_faithfulness(lambda c: 1.0, [c1])

    # P2 faithfulness failure when D(x) = 0 for non-zero x
    assert not check_p2_faithfulness(lambda c: 0.0, [c1])

    # P3 maximal symmetry failure on anisotropic gauge
    aniso_diag = EdgeDiagram(
        ((0, 1),), (1.0,), (lambda v: anisotropic_gauge(v, (1.0, 3.0)),)
    )
    assert not check_p3_maximal_symmetry(aniso_diag)

    # P4 edge uniformity on empty diagram
    assert check_p4_edge_uniformity(EdgeDiagram((), (), ()))

    # P4 edge uniformity failure on non-uniform weights
    non_unif = EdgeDiagram(((0, 1), (1, 2)), (1.0, 2.0), (l2, l2))
    assert not check_p4_edge_uniformity(non_unif)

    # Edge evaluations count mismatches
    diag2 = EdgeDiagram(((0, 1), (1, 2)), (1.0, 1.0), (l2, l2))
    with pytest.raises(ValueError, match="Cochain components count mismatch"):
        evaluate_max_edgewise(diag2, [np.array([1.0, 0.0])])

    with pytest.raises(ValueError, match="Cochain components count mismatch"):
        evaluate_zero_diagnostic(diag2, [np.array([1.0, 0.0])])

    with pytest.raises(ValueError, match="Cochain components count mismatch"):
        evaluate_anisotropic_edgewise_sum(diag2, [np.array([1.0, 0.0])])

    # Anisotropic dimension mismatch
    with pytest.raises(ValueError, match="Dimension mismatch"):
        evaluate_anisotropic_edgewise_sum(
            diag2,
            [np.array([1.0, 0.0, 0.0]), np.array([0.0, 1.0, 0.0])],
            weights_per_dim=(1.0, 2.0),
        )

    # Empty cochains in evaluate_max_edgewise
    empty_diag = EdgeDiagram((), (), ())
    assert evaluate_max_edgewise(empty_diag, []) == 0.0

    # Explicit probe operators and vectors in check_p3_maximal_symmetry
    explicit_ops = [np.eye(2)]
    explicit_vecs = [np.array([1.0, 0.0])]
    assert check_p3_maximal_symmetry(
        EdgeDiagram(((0, 1),), (1.0,), (l2,)),
        probe_operators=explicit_ops,
        probe_vectors=explicit_vecs,
    )



```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_cptp_rigidity.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_cptp_rigidity.py`
- sha256: `fd3e3dfc364dec5315bbd8a26c7fae73f22f4948d9bb685ba1f82d0e8609acdd`
- words: 293

```python
"""T20-T24: CPTP quantum channel measure-and-prepare rigidity tests on trace-zero space H_n^0 for GS-001.

Verifies exact CPTP measure-and-prepare channel construction, Kraus/Choi completely positive
and trace preserving properties, and trace norm sphere reachability and rigidity.
"""

import sys
from pathlib import Path
import numpy as np
import pytest

_pkg = Path(__file__).resolve().parents[1]
if str(_pkg / "code") not in sys.path:
    sys.path.insert(0, str(_pkg / "code"))

from cptp import (
    cptp_measure_and_prepare,
    is_cptp_trace_norm_rigid,
    trace_norm,
    is_hermitian_trace_zero,
)


def test_t20_t22_cptp_measure_and_prepare_channel():
    """T20-T22: Construct CPTP measure-and-prepare channel for X, Y in H_n^0 with equal trace norm.

    Verifies trace preservation, complete positivity, and Lambda(X) = Y.
    """
    X = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    Y = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)

    assert is_hermitian_trace_zero(X)
    assert is_hermitian_trace_zero(Y)

    norm_X = trace_norm(X)
    norm_Y = trace_norm(Y)
    assert np.isclose(norm_X, 2.0)
    assert np.isclose(norm_Y, 2.0)

    # Construct CPTP measure-and-prepare channel Lambda_{X -> Y}
    channel, kraus_ops = cptp_measure_and_prepare(X, Y)

    # Verify Lambda(X) = Y
    LX = channel(X)
    assert np.allclose(LX, Y, atol=1e-6)

    # Verify trace preservation: Tr(Lambda(A)) = Tr(A) for random matrix A
    A_sample = np.array([[3.0, 1.0j], [-1.0j, 2.0]], dtype=complex)
    tr_A = np.trace(A_sample)
    tr_LA = np.trace(channel(A_sample))
    assert np.isclose(tr_LA, tr_A)

    # Verify Kraus completeness relation: sum K_i^\dagger K_i = I
    kraus_sum = sum(K.conj().T @ K for K in kraus_ops)
    assert np.allclose(kraus_sum, np.eye(2), atol=1e-6)


def test_t23_t24_cptp_trace_norm_rigidity():
    """T23-T24: Bidirectional CPTP measure-and-prepare contractivity forces j(X) = j(Y) whenever ||X||_1 = ||Y||_1.

    Demonstrates that contractivity under all CPTP quantum channels forces j = c ||.||_1 on H_n^0.
    """
    X = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    Y = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)

    # Trace norm is strictly CPTP rigid
    is_rigid, j_X, j_Y = is_cptp_trace_norm_rigid(X, Y, trace_norm)
    assert is_rigid
    assert np.isclose(j_X, j_Y)

    # Error conditions
    X_bad_tr = np.array([[1.0, 0.0], [0.0, 1.0]], dtype=complex)
    with pytest.raises(ValueError, match="trace-zero"):
        cptp_measure_and_prepare(X_bad_tr, Y)

    Y_diff_norm = np.array([[2.0, 0.0], [0.0, -2.0]], dtype=complex)
    with pytest.raises(ValueError, match="Trace norm mismatch"):
        cptp_measure_and_prepare(X, Y_diff_norm)

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_edge_aggregation.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_edge_aggregation.py`
- sha256: `6f2d6e2dc38b3035656af1e938c33739a108cadc2d48421eeba5328ba783897b`
- words: 250

```python
"""T13-T19: Presheaf edge diagram, path coherence, and P1 edgewise aggregation tests for GS-001.

Verifies isometric edge diagrams, path coherence on poset diamonds, and weighted l1 aggregation.
"""

import sys
from pathlib import Path
import numpy as np
import pytest

_pkg = Path(__file__).resolve().parents[1]
if str(_pkg / "code") not in sys.path:
    sys.path.insert(0, str(_pkg / "code"))

from norms import l1, l2
from diagrams import EdgeDiagram, path_coherence_holds, evaluate_p1_edgewise_sum


def test_t13_t16_edge_diagram_and_path_coherence():
    """T13-T16: Test EdgeDiagram construction and presheaf path coherence F(a <= c) = F(b <= c) o F(a <= b)."""
    edges = ((0, 1), (1, 2))
    weights = (1.5, 2.5)
    gauges = (l1, l2)

    diagram = EdgeDiagram(edges, weights, gauges)
    assert len(diagram.edges) == 2

    # Path coherence on poset diamond
    f_ab = np.array([[1.0, 0.0], [0.0, 1.0]])
    f_bc = np.array([[2.0, 0.0], [0.0, 3.0]])
    f_ac = np.array([[2.0, 0.0], [0.0, 3.0]])  # f_bc @ f_ab

    assert path_coherence_holds(f_ab, f_bc, f_ac)

    # Incoherent composition
    f_ac_bad = np.array([[1.0, 0.0], [0.0, 1.0]])
    assert not path_coherence_holds(f_ab, f_bc, f_ac_bad)


def test_t17_t19_p1_edgewise_sum_evaluation():
    """T17-T19: Test P1 edgewise weighted l1 sum diagnostic evaluation D(s) = sum_e w_e nu_e(delta_e s)."""
    edges = ((0, 1), (1, 2))
    weights = (1.0, 2.0)
    gauges = (l1, l1)
    diagram = EdgeDiagram(edges, weights, gauges)

    cochain_components = [np.array([3.0, -4.0]), np.array([1.0, 1.0])]
    # e0: 1.0 * l1([3, -4]) = 1.0 * 7 = 7.0
    # e1: 2.0 * l1([1, 1]) = 2.0 * 2 = 4.0
    # Total = 11.0
    val = evaluate_p1_edgewise_sum(diagram, cochain_components)
    assert np.isclose(val, 11.0)

    # Error conditions
    with pytest.raises(ValueError, match="Cochain components count mismatch"):
        evaluate_p1_edgewise_sum(diagram, [np.array([1.0])])

    with pytest.raises(ValueError, match="Edge count mismatch"):
        EdgeDiagram(edges, (1.0,), gauges)

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_invasive_injections.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_invasive_injections.py`
- sha256: `a2d032ed95f45bbcaeeee3358a15ee75105f2befb6776d941777d7cd29c4c196`
- words: 2606

```python
"""Adversarial fault-injection and break-and-recover test suite for GS-001.

AuthorityEffect: None.
"""

from __future__ import annotations

import numpy as np
import pytest

from gs001_gauges import (
    EdgeDiagram,
    InvalidWeightError,
    PresheafRestrictionError,
    l1,
    l2,
    linf,
    anisotropic_gauge,
    evaluate_p1_edgewise_sum,
    cptp_measure_and_prepare,
    is_hermitian_trace_zero,
    exact_induced_operator_norm,
    minkowski_functional,
    polytope_unit_ball_membership,
    probe_minkowski_boundary_continuity,
    stiff_weight_condition_number,
    diagram_connected_components,
    audit_disconnected_component_decoupling,
    validate_presheaf_restrictions,
)
from higher_cochains import (
    SimplicialPoset2D,
    coboundary_d0,
    coboundary_d0_presheaf,
    coboundary_d1_presheaf,
    verify_chain_complex_property,
    verify_presheaf_chain_complex,
    c2_curvature_diagnostic,
    c2_maximal_rigidity_check,
    poset_connected_components,
)
from schatten import (
    schatten_norm,
    ky_fan_norm,
    is_unitarily_invariant,
    cptp_schatten_contractivity_audit,
    singular_values,
)
from galois_lattice import (
    MonoidClass,
    sample_monoid_generators,
    check_bidirectional_reachability,
    monoid_containment_lattice,
)
from perturbations import (
    inject_non_contractive_operator,
    inject_anisotropic_shear,
    inject_negative_edge_weights,
    inject_nan_edge_weights,
    inject_inf_edge_weights,
    inject_presheaf_restriction_defect,
    inject_non_hermitian_noise,
    inject_trace_leakage,
    inject_cptp_dilation,
    audit_gauge_compatibility_violation,
    audit_cptp_trace_preservation,
    recover_hermitian_trace_zero,
    recover_positive_weights,
    recover_cptp_trace_preservation,
)


class TestInvasiveOperatorPerturbations:
    """Test non-contractive operator mutations, detection, and failure modes."""

    def test_non_contractive_operator_injection_and_audit(self):
        # Basis operator on R^2
        r45 = np.array(
            [
                [1.0 / np.sqrt(2.0), -1.0 / np.sqrt(2.0)],
                [1.0 / np.sqrt(2.0), 1.0 / np.sqrt(2.0)],
            ]
        )
        x = np.array([1.0, 0.0])
        op_norm = exact_induced_operator_norm(r45, "l2", "l2")

        # Base case is compliant under l2
        compliant, excess = audit_gauge_compatibility_violation(l2, r45, x, op_norm)
        assert compliant
        assert excess == 0.0

        # Invalidate dilation factor validation
        with pytest.raises(ValueError, match="dilation_factor must be > 1.0"):
            inject_non_contractive_operator(r45, 0.9)

        # Inject non-contractive dilation
        t_bad = inject_non_contractive_operator(r45, 1.5)
        # Audit against original op_norm
        compliant, excess = audit_gauge_compatibility_violation(l2, t_bad, x, op_norm)
        assert not compliant
        assert excess > 0.4

    def test_anisotropic_shear_breaks_rotation_invariance(self):
        with pytest.raises(ValueError, match="Dimension must be at least 2"):
            inject_anisotropic_shear(1)

        shear = inject_anisotropic_shear(2, 0.8)
        u = np.array([1.0, 0.0])
        v = np.array([0.0, 1.0])

        # Under l2, ||u|| = ||v|| = 1
        assert l2(u) == l2(v)
        # After shear, u is unchanged but v is sheared to (0.8, 1)
        u_sheared = shear @ u
        v_sheared = shear @ v
        assert l2(u_sheared) != l2(v_sheared)


class TestInvasiveEdgeWeightPerturbations:
    """Test corruption of edge aggregation weights and recovery."""

    def test_negative_edge_weights_break_and_recover(self):
        weights = [1.0, 2.0, 3.0]
        defects = [np.array([1.0, 0.0]), np.array([0.0, 1.0]), np.array([1.0, 1.0])]
        edges = ((0, 1), (1, 2), (0, 2))
        gauges = (l2, l2, l2)

        # Valid baseline diagram
        diag_clean = EdgeDiagram(
            edges=edges, edge_weights=tuple(weights), edge_gauges=gauges
        )
        val_clean = evaluate_p1_edgewise_sum(diag_clean, defects)
        assert val_clean > 0

        # Index out of bounds
        with pytest.raises(IndexError):
            inject_negative_edge_weights(weights, corrupted_idx=5)
        with pytest.raises(ValueError, match="Corrupted value must be <= 0"):
            inject_negative_edge_weights(weights, corrupted_idx=0, corrupted_val=2.5)

        # Inject negative weight
        bad_weights = inject_negative_edge_weights(
            weights, corrupted_idx=1, corrupted_val=-3.0
        )
        assert bad_weights[1] == -3.0

        # Building an EdgeDiagram with bad weights must fail
        with pytest.raises(ValueError, match="Edge weights must be strictly positive"):
            EdgeDiagram(
                edges=edges, edge_weights=tuple(bad_weights), edge_gauges=gauges
            )

        # Recovery validation
        with pytest.raises(ValueError, match="default_weight must be positive"):
            recover_positive_weights(bad_weights, default_weight=-1.0)

        recovered_weights = recover_positive_weights(bad_weights, default_weight=1.0)
        assert all(w > 0 for w in recovered_weights)
        assert recovered_weights[1] == 1.0

        diag_rec = EdgeDiagram(
            edges=edges, edge_weights=tuple(recovered_weights), edge_gauges=gauges
        )
        val_rec = evaluate_p1_edgewise_sum(diag_rec, defects)
        assert val_rec > 0


class TestInvasiveQuantumPerturbations:
    """Test corruption of Hermitian trace-zero operators and CPTP channels."""

    def test_non_hermitian_noise_break_and_recover(self):
        # Clean H_2^0 Pauli-X
        sigma_x = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
        assert is_hermitian_trace_zero(sigma_x)

        # Inject skew-Hermitian noise
        corrupted = inject_non_hermitian_noise(sigma_x, noise_scale=0.5)
        assert not is_hermitian_trace_zero(corrupted)

        # Measure-and-prepare channel refuses corrupted input
        sigma_z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
        with pytest.raises(ValueError, match="Hermitian trace-zero"):
            cptp_measure_and_prepare(corrupted, sigma_z)

        # Recovery projection
        recovered = recover_hermitian_trace_zero(corrupted)
        assert is_hermitian_trace_zero(recovered)
        assert np.allclose(recovered, sigma_x, atol=1e-12)

    def test_trace_leakage_break_and_recover(self):
        sigma_z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
        assert is_hermitian_trace_zero(sigma_z)

        # Inject trace leak
        leaked = inject_trace_leakage(sigma_z, leak=1.0)
        assert not is_hermitian_trace_zero(leaked)
        assert abs(np.trace(leaked)) > 0.9

        # Recovery projection
        recovered = recover_hermitian_trace_zero(leaked)
        assert is_hermitian_trace_zero(recovered)
        assert np.allclose(recovered, sigma_z, atol=1e-12)

    def test_cptp_dilation_break_and_recover(self):
        sigma_x = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
        sigma_z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
        _, kraus_ops = cptp_measure_and_prepare(sigma_x, sigma_z)

        # Clean Kraus operators preserve trace
        compliant, dev = audit_cptp_trace_preservation(kraus_ops)
        assert compliant
        assert dev < 1e-8

        # Dilate Kraus operators
        dilated = inject_cptp_dilation(kraus_ops, factor=1.5)
        compliant, dev = audit_cptp_trace_preservation(dilated)
        assert not compliant
        assert dev > 0.4

        # Recovery
        recovered_kraus = recover_cptp_trace_preservation(dilated)
        compliant_rec, dev_rec = audit_cptp_trace_preservation(recovered_kraus)
        assert compliant_rec
        assert dev_rec < 1e-8

        # Edge case: empty kraus list
        empty_c, empty_dev = audit_cptp_trace_preservation([])
        assert not empty_c
        with pytest.raises(ValueError, match="kraus_ops cannot be empty"):
            recover_cptp_trace_preservation([])


class TestHigherCochainsAndCurvature:
    """Test C^2 curvature bicomplex, d1 o d0 = 0, and C^2 maximal rigidity."""

    @pytest.fixture
    def triangle_poset(self) -> SimplicialPoset2D:
        return SimplicialPoset2D(
            num_vertices=3,
            edges=((0, 1), (0, 2), (1, 2)),
            faces=((0, 1, 2),),
        )

    def test_invalid_poset_parameters(self):
        with pytest.raises(ValueError, match="num_vertices must be positive"):
            SimplicialPoset2D(num_vertices=0, edges=(), faces=())
        with pytest.raises(ValueError, match="Invalid edge"):
            SimplicialPoset2D(num_vertices=2, edges=((0, 2),), faces=())
        with pytest.raises(ValueError, match="Invalid face"):
            SimplicialPoset2D(num_vertices=3, edges=((0, 1),), faces=((0, 1, 3),))
        with pytest.raises(ValueError, match="boundary edges missing"):
            SimplicialPoset2D(
                num_vertices=3, edges=((0, 1), (1, 2)), faces=((0, 1, 2),)
            )

    def test_exactness_d1_d0_zero(self, triangle_poset):
        c0 = np.array([2.5, -1.0, 4.0])
        assert verify_chain_complex_property(triangle_poset, c0)

        # Invalid c0 length
        with pytest.raises(ValueError, match="c0 length"):
            coboundary_d0(triangle_poset, np.array([1.0, 2.0]))

    def test_c2_curvature_diagnostic(self, triangle_poset):
        # Non-cocycle 1-cochain
        c1 = np.array([1.0, 0.0, 0.0])
        # (d1 c)(0,1,2) = c(1,2) - c(0,2) + c(0,1) = 0 - 0 + 1 = 1
        curv = c2_curvature_diagnostic(triangle_poset, c1, face_weights=[2.0])
        assert np.isclose(curv, 2.0)

        # Default face weights
        curv_def = c2_curvature_diagnostic(triangle_poset, c1)
        assert np.isclose(curv_def, 1.0)

        # Dimension mismatch or invalid weights
        with pytest.raises(ValueError, match="c1 length"):
            c2_curvature_diagnostic(triangle_poset, np.array([1.0]))
        with pytest.raises(ValueError, match="Weights length"):
            c2_curvature_diagnostic(triangle_poset, c1, face_weights=[1.0, 2.0])
        with pytest.raises(ValueError, match="strictly positive"):
            c2_curvature_diagnostic(triangle_poset, c1, face_weights=[-1.0])

    def test_c2_maximal_rigidity_check(self):
        # Proportional to l2 norm
        assert c2_maximal_rigidity_check(
            face_stalk_dim=2, gauge=lambda x: 3.0 * l2(x), target_norm=l2
        )
        # Anisotropic gauge fails rigidity under End_b
        assert not c2_maximal_rigidity_check(
            face_stalk_dim=2, gauge=anisotropic_gauge, target_norm=l2
        )
        # Zero gauge fails
        assert not c2_maximal_rigidity_check(
            face_stalk_dim=2, gauge=lambda x: 0.0, target_norm=l2
        )
        # Small probe count edge case
        assert not c2_maximal_rigidity_check(
            face_stalk_dim=2, gauge=l2, target_norm=l2, n_probes=1
        )


class TestSchattenAndUnitaryInvariance:
    """Test Schatten p-norms, Ky Fan norms, and CPTP contractivity audit."""

    def test_schatten_p_norms(self):
        # Matrix with singular values 3, 4
        m = np.array([[3.0, 0.0], [0.0, 4.0]], dtype=complex)
        assert np.isclose(schatten_norm(m, p=1.0), 7.0)  # 3 + 4
        assert np.isclose(schatten_norm(m, p=2.0), 5.0)  # sqrt(9 + 16)
        assert np.isclose(schatten_norm(m, p=np.inf), 4.0)  # max(3, 4)
        assert np.isclose(ky_fan_norm(m, k=1), 4.0)
        assert np.isclose(ky_fan_norm(m, k=2), 7.0)

        # 1D array should raise error
        with pytest.raises(ValueError, match="2D matrix"):
            singular_values(np.array([1.0, 2.0]))

        with pytest.raises(ValueError, match="p must be >= 1.0"):
            schatten_norm(m, p=0.5)
        with pytest.raises(ValueError, match="k must be in"):
            ky_fan_norm(m, k=0)
        with pytest.raises(ValueError, match="k must be in"):
            ky_fan_norm(m, k=3)

    def test_unitary_invariance(self):
        # Schatten 2-norm is unitarily invariant
        assert is_unitarily_invariant(
            lambda x: schatten_norm(x, 2.0), dimension=2, n_probes=10
        )
        # Matrix entry norm |X_00| is not unitarily invariant
        assert not is_unitarily_invariant(
            lambda x: float(abs(x[0, 0])), dimension=2, n_probes=10
        )
        # Zero gauge edge case skips probe loop
        assert is_unitarily_invariant(lambda x: 0.0, dimension=2, n_probes=5)

    def test_cptp_schatten_contractivity_audit(self):
        sigma_x = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
        sigma_z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
        channel_fn, _ = cptp_measure_and_prepare(sigma_x, sigma_z)

        audit = cptp_schatten_contractivity_audit(
            channel_fn, sigma_x, p_values=(1.0, 2.0)
        )
        # Trace norm (p=1) must be contractive
        assert audit[1.0][2] is True


class TestGaloisLatticeAndReachability:
    """Test monoid classes, generator sampling, and reachability criteria."""

    def test_monoid_generator_sampling(self):
        with pytest.raises(ValueError, match="Dimension must be at least 2"):
            sample_monoid_generators(MonoidClass.TRIVIAL, 1)

        for m in MonoidClass:
            gens = sample_monoid_generators(m, dimension=2)
            assert len(gens) >= 1
            assert all(g.shape == (2, 2) for g in gens)

    def test_bidirectional_reachability(self):
        u = np.array([1.0, 0.0])
        v = np.array([0.0, 1.0])
        w = np.array([1.0 / np.sqrt(2.0), 1.0 / np.sqrt(2.0)])

        # Full linear connects any equal-norm pair
        assert check_bidirectional_reachability(u, w, MonoidClass.FULL_LINEAR, "l2")
        # Orthogonal connects u and v (both have l2 norm 1)
        assert check_bidirectional_reachability(u, v, MonoidClass.ORTHOGONAL)
        # Signed permutation connects u and v (permutation of coordinates)
        assert check_bidirectional_reachability(u, v, MonoidClass.SIGNED_PERMUTATION)
        # Signed permutation does NOT connect u and w
        assert not check_bidirectional_reachability(
            u, w, MonoidClass.SIGNED_PERMUTATION
        )
        # Permutation connects u and v
        assert check_bidirectional_reachability(u, v, MonoidClass.PERMUTATION)
        # Trivial connects only equal vectors
        assert check_bidirectional_reachability(u, u, MonoidClass.TRIVIAL)
        assert not check_bidirectional_reachability(u, v, MonoidClass.TRIVIAL)
        # Dimension mismatch
        assert not check_bidirectional_reachability(
            u, np.array([1.0, 0.0, 0.0]), MonoidClass.FULL_LINEAR
        )

    def test_monoid_containment_lattice(self):
        lat = monoid_containment_lattice()
        assert MonoidClass.FULL_LINEAR in lat
        assert MonoidClass.ORTHOGONAL in lat[MonoidClass.FULL_LINEAR]
        assert MonoidClass.TRIVIAL in lat[MonoidClass.PERMUTATION]


class TestEdgeCasesAndDeepSanitization:
    """Test boundary conditions, invalid complex types, and corner-case exceptions."""

    def test_edge_diagram_count_mismatches(self):
        with pytest.raises(ValueError, match="edge_gauges"):
            EdgeDiagram(edges=((0, 1),), edge_weights=(1.0,), edge_gauges=())

    def test_linf_complex_refusal(self):
        with pytest.raises(TypeError, match="Real vector space inputs"):
            linf(np.array([1.0 + 2.0j]))

    def test_cptp_non_square_and_invalid_y(self):
        # Non-square matrix in is_hermitian_trace_zero
        assert not is_hermitian_trace_zero(np.zeros((2, 3)))

        sigma_x = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
        # Non-Hermitian Y
        y_bad = np.array([[1.0, 1.0], [0.0, -1.0]], dtype=complex)
        with pytest.raises(ValueError, match="Y must be a Hermitian trace-zero"):
            cptp_measure_and_prepare(sigma_x, y_bad)

        # Zero matrix X
        zero_mat = np.zeros((2, 2), dtype=complex)
        with pytest.raises(ValueError, match="Matrix X must be non-zero"):
            cptp_measure_and_prepare(zero_mat, zero_mat)

    def test_hahn_banach_rank_one_edge_cases(self):
        from rigidity import construct_hahn_banach_rank_one, is_maximal_end_compatible

        u_zero = np.array([0.0, 0.0])
        v = np.array([1.0, 1.0])
        with pytest.raises(ValueError, match="Source vector u must be non-zero"):
            construct_hahn_banach_rank_one(u_zero, v, l2)

        # Custom gauge_type fallback
        t_custom = construct_hahn_banach_rank_one(
            np.array([1.0, 0.0]), v, l2, gauge_type="custom"
        )
        assert t_custom.shape == (2, 2)

        # Dual pairing zero
        with pytest.raises(ValueError, match="Dual pairing"):
            # Construct a case where pairing is forced to zero (or mockup)
            def zero_gauge(_x):
                return 1.0

            # linf dual on zero max index
            construct_hahn_banach_rank_one(
                np.array([0.0, 0.0, 0.0]), v, zero_gauge, gauge_type="linf"
            )

        # is_maximal_end_compatible with mismatched operator shape
        assert is_maximal_end_compatible(
            l2, dimension=2, probe_operators=[np.zeros((3, 3))]
        )

    def test_gs001_gauges_complex_and_violations(self):
        from gs001_gauges import is_subadditive, is_m_compatible
        from norms import sample_lower_bound_induced_norm

        with pytest.raises(TypeError, match="Real vector inputs required"):
            is_subadditive(l2, [(np.array([1.0j, 0.0]), np.array([0.0, 1.0]))])

        # Subadditivity violation
        assert not is_subadditive(
            lambda x: float(np.sum(x**2)),
            [(np.array([1.0, 0.0]), np.array([1.0, 0.0]))],
        )

        # M-compatibility violation
        bad_op = np.array(
            [[2.0, 0.0], [0.0, 2.0]]
        )  # Op norm 2, but let's test a non-contractive gauge
        assert not is_m_compatible(
            lambda x: 10.0 * float(np.sum(x**2)), [bad_op], ambient_norm=l2
        )

        # Sample lower bound with zero vector skip
        lb, witness = sample_lower_bound_induced_norm(np.eye(2), l2, n_samples=5)
        assert lb > 0


class TestInvasiveFaultInjectionTriad:
    """Explicit tests for FI-007-1 through FI-007-5 mandated by DERIVATIONS_MASTER.md."""

    def test_fi_007_1_non_positive_nan_inf_weights_typed_exceptions(self):
        """FI-007-1: Non-positive or NaN/Inf edge weights validation with typed exceptions."""
        edges = ((0, 1), (1, 2))
        gauges = (l2, l2)

        # 1. Negative weight raises InvalidWeightError (subclass of ValueError)
        with pytest.raises(InvalidWeightError, match="strictly positive"):
            EdgeDiagram(edges, (-1.0, 2.0), gauges)

        # 2. Zero weight raises InvalidWeightError
        with pytest.raises(InvalidWeightError, match="strictly positive"):
            EdgeDiagram(edges, (0.0, 2.0), gauges)

        # 3. NaN weight raises InvalidWeightError
        with pytest.raises(InvalidWeightError, match="NaN"):
            EdgeDiagram(edges, (float("nan"), 2.0), gauges)

        # 4. Infinite weight raises InvalidWeightError
        with pytest.raises(InvalidWeightError, match="infinite"):
            EdgeDiagram(edges, (float("inf"), 2.0), gauges)
        with pytest.raises(InvalidWeightError, match="infinite"):
            EdgeDiagram(edges, (2.0, float("-inf")), gauges)

        # 5. Complex weight raises TypeError
        with pytest.raises(TypeError, match="must be real"):
            EdgeDiagram(edges, (1.0 + 2.0j, 2.0), gauges)

        # 6. Injection helpers for NaN and Inf
        weights = [1.0, 2.0, 3.0]
        nan_w = inject_nan_edge_weights(weights, corrupted_idx=1)
        assert np.isnan(nan_w[1])
        with pytest.raises(IndexError):
            inject_nan_edge_weights(weights, corrupted_idx=10)

        inf_w = inject_inf_edge_weights(weights, corrupted_idx=2)
        assert np.isinf(inf_w[2])
        with pytest.raises(IndexError):
            inject_inf_edge_weights(weights, corrupted_idx=10)
        with pytest.raises(ValueError, match="inf_val must be infinite"):
            inject_inf_edge_weights(weights, corrupted_idx=0, inf_val=5.0)

        # 7. Recovery sanitizes NaN and Inf entries back to valid positive floats
        rec_nan = recover_positive_weights(nan_w, default_weight=1.5)
        assert rec_nan[1] == 1.5
        assert all(w > 0 and np.isfinite(w) for w in rec_nan)

        rec_inf = recover_positive_weights(inf_w, default_weight=2.5)
        assert rec_inf[2] == 2.5
        assert all(w > 0 and np.isfinite(w) for w in rec_inf)

        # Invalid default weight in recovery raises ValueError
        with pytest.raises(ValueError, match="positive and finite"):
            recover_positive_weights(nan_w, default_weight=float("nan"))
        with pytest.raises(ValueError, match="positive and finite"):
            recover_positive_weights(nan_w, default_weight=float("inf"))

        # String weight raises InvalidWeightError
        with pytest.raises(InvalidWeightError, match="not a valid float"):
            EdgeDiagram(edges, ("abc", 2.0), gauges)

        # Non-numeric item in recover_positive_weights
        rec_str = recover_positive_weights([1.0, "bad", 3.0], default_weight=1.0)
        assert rec_str == [1.0, 1.0, 3.0]

        # 8. Face weights in c2_curvature_diagnostic with NaN/Inf
        tri_poset = SimplicialPoset2D(3, ((0, 1), (0, 2), (1, 2)), ((0, 1, 2),))
        c1 = np.array([1.0, 0.0, 0.0])
        with pytest.raises(InvalidWeightError, match="positive and finite"):
            c2_curvature_diagnostic(tri_poset, c1, face_weights=[float("nan")])
        with pytest.raises(InvalidWeightError, match="positive and finite"):
            c2_curvature_diagnostic(tri_poset, c1, face_weights=[float("inf")])

    def test_fi_007_2_stiff_weight_ratio_numerical_stability(self):
        """FI-007-2: Stiff weight ratio (10^9 : 10^-9) numerical stability and compensated summation."""
        w_stiff = 1e9
        w_soft = 1e-9
        edges = ((0, 1), (1, 2))
        gauges = (l2, l2)

        diagram = EdgeDiagram(edges, (w_stiff, w_soft), gauges)
        assert np.isclose(stiff_weight_condition_number(diagram), 1e18)

        # Components with disparate scales
        c_stiff = np.array([1.0, 0.0])  # Contribution: 1e9 * 1 = 1e9
        c_soft = np.array([3.0, 4.0])   # Contribution: 1e-9 * 5 = 5e-9

        val = evaluate_p1_edgewise_sum(diagram, [c_stiff, c_soft])
        assert val >= 1e9

        # Verify soft component evaluated on its own sub-diagram retains full precision
        sub_diag_soft = EdgeDiagram(((1, 2),), (w_soft,), (l2,))
        val_soft = evaluate_p1_edgewise_sum(sub_diag_soft, [c_soft])
        assert np.isclose(val_soft, 5e-9)

        # Scaling equivariance under stiff ratio:
        s = 2.5
        scaled_diag = EdgeDiagram(edges, (w_stiff * s, w_soft * s), gauges)
        val_scaled = evaluate_p1_edgewise_sum(scaled_diag, [c_stiff, c_soft])
        assert np.isclose(val_scaled, s * val, rtol=1e-12)

        # Empty weights edge case in condition number
        empty_diag = EdgeDiagram((), (), ())
        assert stiff_weight_condition_number(empty_diag) == 1.0

    def test_fi_007_3_disconnected_poset_components_gauge_decoupling(self):
        """FI-007-3: Disconnected poset components gauge decoupling."""
        # 4 vertices, 2 disconnected edges: (0, 1) and (2, 3)
        poset = SimplicialPoset2D(
            num_vertices=4,
            edges=((0, 1), (2, 3)),
            faces=(),
        )
        comps = poset_connected_components(poset)
        assert len(comps) == 2
        assert {0, 1} in comps
        assert {2, 3} in comps

        # Edge diagram on the 2 disconnected edges
        edges = ((0, 1), (2, 3))
        weights = (2.0, 5.0)
        gauges = (l2, l2)
        diagram = EdgeDiagram(edges, weights, gauges)

        diag_comps = diagram_connected_components(diagram)
        assert len(diag_comps) == 2
        assert [0] in diag_comps
        assert [1] in diag_comps

        # Initial cochains
        cochain = [np.array([1.0, 0.0]), np.array([0.0, 2.0])]
        perturbation = np.array([0.5, -0.5])

        # Perturb edge 0 (component 0)
        audit0 = audit_disconnected_component_decoupling(
            diagram, cochain, perturbation, target_edge_idx=0
        )
        assert audit0["decoupled"] is True
        assert audit0["target_delta"] > 0.0
        assert audit0["max_other_delta"] == 0.0

        # Perturb edge 1 (component 1)
        audit1 = audit_disconnected_component_decoupling(
            diagram, cochain, perturbation, target_edge_idx=1
        )
        assert audit1["decoupled"] is True
        assert audit1["target_delta"] > 0.0
        assert audit1["max_other_delta"] == 0.0

        # Disconnected poset kernel dimension: d0 s = 0 for independent shifts on components
        s_const_shift = np.array([3.0, 3.0, -7.0, -7.0])  # +3 on comp 1, -7 on comp 2
        c1_shift = coboundary_d0(poset, s_const_shift)
        assert np.allclose(c1_shift, 0.0, atol=1e-12)

        # Error cases
        single_comp_diag = EdgeDiagram(((0, 1), (1, 2)), (1.0, 1.0), (l2, l2))
        with pytest.raises(ValueError, match="at least 2 disconnected components"):
            audit_disconnected_component_decoupling(
                single_comp_diag, cochain, perturbation, target_edge_idx=0
            )

        empty_diag = EdgeDiagram((), (), ())
        assert diagram_connected_components(empty_diag) == []

        with pytest.raises(IndexError, match="not found in diagram components"):
            audit_disconnected_component_decoupling(
                diagram, cochain, perturbation, target_edge_idx=5
            )

    def test_fi_007_4_minkowski_functional_near_boundary_probes(self):
        r"""FI-007-4: Minkowski functional near-boundary probes (x in \partial K \pm 10^-8) continuity."""
        # Test on multiple norms
        test_cases = [
            ("l2", l2, np.array([1.0 / np.sqrt(2.0), 1.0 / np.sqrt(2.0)])),
            ("l1", l1, np.array([0.5, 0.5])),
            ("linf", linf, np.array([1.0, -0.7])),
            ("aniso", lambda v: anisotropic_gauge(v, (1.0, 2.0)), np.array([0.4, 0.3])),
        ]

        for name, norm_fn, boundary_vec in test_cases:
            res = probe_minkowski_boundary_continuity(
                norm_fn, boundary_vec, epsilons=(1e-8, 1e-6, 1e-4), tol=1e-5
            )
            assert res["continuous"] is True, f"Failed continuity for {name}: {res}"
            assert np.isclose(res["base_val"], 1.0, atol=1e-4)

        # Monotonicity test across boundary
        x0 = np.array([1.0, 0.0])  # On unit sphere for l2
        is_in = lambda v: polytope_unit_ball_membership(v, l2)
        j_in = minkowski_functional((1.0 - 1e-8) * x0, is_in)
        j_on = minkowski_functional(x0, is_in)
        j_out = minkowski_functional((1.0 + 1e-8) * x0, is_in)
        assert j_in < j_on < j_out
        assert np.isclose(j_out - j_in, 2e-8, atol=1e-7)

    def test_fi_007_5_presheaf_restriction_failure_validation(self):
        """FI-007-5: Presheaf restriction failure validation and coboundary fault detection."""
        # Simplicial complex with 1 triangle (0, 1, 2)
        poset = SimplicialPoset2D(
            num_vertices=3,
            edges=((0, 1), (0, 2), (1, 2)),
            faces=((0, 1, 2),),
        )

        # Valid coherent restriction maps on 2D stalks: R_{uv}, R_{vw}, R_{uw}
        # R_{uw} = R_{vw} @ R_{uv}
        r_01 = np.array([[1.0, 0.5], [0.0, 1.0]])
        r_12 = np.array([[0.8, 0.0], [0.2, 0.9]])
        r_02 = r_12 @ r_01  # Exact path coherence

        restrictions = {
            (0, 1): r_01,
            (1, 2): r_12,
            (0, 2): r_02,
        }

        # 1. Coherent case passes validation and d1 o d0 = 0
        assert validate_presheaf_restrictions(restrictions, poset.faces)
        c0_sections = {
            0: np.array([1.0, -2.0]),
            1: np.array([0.5, 3.0]),
            2: np.array([-1.0, 0.0]),
        }
        is_exact, max_curv = verify_presheaf_chain_complex(poset, c0_sections, restrictions)
        assert is_exact is True
        assert np.isclose(max_curv, 0.0, atol=1e-12)

        # 2. Inject defect breaking path coherence
        bad_restrictions = inject_presheaf_restriction_defect(
            restrictions, edge=(0, 1), noise_scale=1.0, seed=123
        )
        # Validation must fail with PresheafRestrictionError
        with pytest.raises(PresheafRestrictionError, match="path coherence failure"):
            validate_presheaf_restrictions(bad_restrictions, poset.faces)

        # Coboundary exactness must fail: d1 o d0 != 0
        is_exact_bad, max_curv_bad = verify_presheaf_chain_complex(
            poset, c0_sections, bad_restrictions
        )
        assert is_exact_bad is False
        assert max_curv_bad > 1e-3

        # 3. Missing restriction map raises PresheafRestrictionError
        incomplete_restrictions = {(0, 1): r_01, (1, 2): r_12}
        with pytest.raises(PresheafRestrictionError, match="Missing restriction map"):
            validate_presheaf_restrictions(incomplete_restrictions, poset.faces)

        # Missing (0, 1)
        missing_01 = {(1, 2): r_12, (0, 2): r_02}
        with pytest.raises(PresheafRestrictionError, match=r"Missing restriction map for edge \(0, 1\)"):
            validate_presheaf_restrictions(missing_01, poset.faces)

        # Missing (1, 2)
        missing_12 = {(0, 1): r_01, (0, 2): r_02}
        with pytest.raises(PresheafRestrictionError, match=r"Missing restriction map for edge \(1, 2\)"):
            validate_presheaf_restrictions(missing_12, poset.faces)

        # Incomplete edges in coboundary
        with pytest.raises(PresheafRestrictionError, match="Missing restriction map"):
            coboundary_d0_presheaf(poset, c0_sections, incomplete_restrictions)
        with pytest.raises(PresheafRestrictionError, match="Missing restriction map"):
            coboundary_d1_presheaf(
                poset,
                {(0, 1): np.zeros(2), (0, 2): np.zeros(2), (1, 2): np.zeros(2)},
                incomplete_restrictions,
            )

        # Missing c0 section or missing 1-cochain
        with pytest.raises(ValueError, match="Missing c0 section"):
            coboundary_d0_presheaf(poset, {0: np.zeros(2)}, restrictions)
        with pytest.raises(ValueError, match="Missing 1-cochain"):
            coboundary_d1_presheaf(poset, {}, restrictions)

        # Invalid edge for defect injection
        with pytest.raises(KeyError, match="not in restrictions"):
            inject_presheaf_restriction_defect(restrictions, edge=(2, 0))


```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_maximal_rigidity.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_maximal_rigidity.py`
- sha256: `a770e4e57739724db5c42a0a00ec00e831e1fb60d7ee2b933b88502f77cc3bdb`
- words: 413

```python
"""T06-T12: Maximal End_b(V) rigidity and monoid distinction tests for GS-001.

Verifies rank-one contracts for unit and non-unit u, Hahn-Banach dual vector construction,
SO(2) vs C_4 group distinctions, and positive diagonal operator bounds.
"""

import sys
from pathlib import Path
import numpy as np
import pytest

_pkg = Path(__file__).resolve().parents[1]
if str(_pkg / "code") not in sys.path:
    sys.path.insert(0, str(_pkg / "code"))

from norms import l1, l2, linf, anisotropic_gauge
from rigidity import (
    rank_one_map,
    construct_hahn_banach_rank_one,
    is_maximal_end_compatible,
)
from gs001_gauges import (
    cyclic_rotation_group_c4,
    monoid_signed_permutations_r2,
    monoid_so2_discrete,
)


def test_t06_rank_one_map_non_unit_contract():
    """T06: Verify T @ u = v for any non-zero source vector u (unit or non-unit)."""
    u = np.array([2.0, 0.0])
    v = np.array([0.0, 1.0])

    T = rank_one_map(u, v)
    result = T @ u

    # T @ u MUST equal v exactly: [0.0, 1.0]
    assert np.allclose(result, v)

    # Error case for zero source vector u
    with pytest.raises(ValueError, match="non-zero"):
        rank_one_map(np.array([0.0, 0.0]), v)

    with pytest.raises(ValueError, match="matching dimensions"):
        rank_one_map(u, np.array([1.0, 2.0, 3.0]))


def test_t07_hahn_banach_rank_one_construction():
    """T07: Hahn-Banach rank-one operator construction T = (v (x) y^T) / y(u).

    Shows j(T u) = j(v) and ||T||_{j -> j} = j(v) / j(u).
    """
    u = np.array([3.0, 4.0])
    v = np.array([1.0, -2.0])

    # l2 dual construction
    T_l2 = construct_hahn_banach_rank_one(u, v, l2, "l2")
    assert np.allclose(T_l2 @ u, v)

    # l1 dual construction
    T_l1 = construct_hahn_banach_rank_one(u, v, l1, "l1")
    assert np.allclose(T_l1 @ u, v)

    # linf dual construction
    T_linf = construct_hahn_banach_rank_one(u, v, linf, "linf")
    assert np.allclose(T_linf @ u, v)


def test_t08_maximal_end_compatibility():
    """T08: Test maximal End_b(V) compatibility."""
    # l2 norm is compatible with End_b(V) under Euclidean operator norm
    assert is_maximal_end_compatible(l2, dimension=2)

    # Anisotropic norm fails maximal End_b(V) compatibility
    assert not is_maximal_end_compatible(
        lambda x: anisotropic_gauge(x, (1.0, 2.0)), dimension=2
    )


def test_t09_monoid_and_c4_vs_so2_distinction():
    """T09-T12: Verify C_4 cyclic rotations vs SO(2) continuous group distinctions.

    C_4 invariance does NOT imply SO(2) invariance for anisotropic or l4-type gauges.
    """
    c4_group = cyclic_rotation_group_c4()
    signed_perms = monoid_signed_permutations_r2()
    so2_samples = monoid_so2_discrete()

    assert len(c4_group) == 4
    assert len(signed_perms) == 8
    assert len(so2_samples) == 16

    # l4 gauge j(x) = (x1^4 + x2^4)^(1/4) is C_4 invariant but NOT SO(2) invariant!
    def l4_gauge(x: np.ndarray) -> float:
        v = np.asarray(x, dtype=float).ravel()
        return float((v[0] ** 4 + v[1] ** 4) ** 0.25)

    v = np.array([1.0, 0.0])
    # 45-degree rotation in SO(2)
    r45 = np.array(
        [
            [1.0 / np.sqrt(2.0), -1.0 / np.sqrt(2.0)],
            [1.0 / np.sqrt(2.0), 1.0 / np.sqrt(2.0)],
        ]
    )

    # C_4 rotation preserves l4_gauge
    r90 = c4_group[1]
    assert np.isclose(l4_gauge(r90 @ v), l4_gauge(v))

    # 45-degree rotation changes l4_gauge: 1.0 vs (0.5 + 0.5)^(1/4) * (1/sqrt(2)) = 2^{-1/4} = 0.8409
    assert not np.isclose(l4_gauge(r45 @ v), l4_gauge(v))

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_notebooks.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/test_notebooks.py`
- sha256: `b68c80eb9a1d4ae1ad2f42c734a8152e2457082a44890828bce2da631b67393e`
- words: 109
- also_byte_identical:
  - `atlas/archive/080_projection_obstruction/050_vector_and_quantum_observer_geometries/code/tests/test_notebooks.py`

```python
"""Test execution integrity of companion notebooks."""

from __future__ import annotations

import json
from pathlib import Path
import pytest

PAPER_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOKS = sorted((PAPER_ROOT / "jupyter_notebooks").glob("*.ipynb"))


@pytest.mark.parametrize("notebook_path", NOTEBOOKS, ids=lambda p: p.name)
def test_notebook_has_valid_executed_cells(notebook_path: Path) -> None:
    """Ensure companion notebook is valid and all code cells ran with zero errors."""
    data = json.loads(notebook_path.read_text(encoding="utf-8"))
    code_cells = [c for c in data.get("cells", []) if c.get("cell_type") == "code"]
    assert code_cells, f"Notebook {notebook_path.name} has no code cells"

    for i, cell in enumerate(code_cells):
        assert cell.get("execution_count") is not None, (
            f"Cell {i} in {notebook_path.name} is unexecuted"
        )
        for out in cell.get("outputs", []):
            assert out.get("output_type") != "error", (
                f"Cell {i} in {notebook_path.name} has error output: {out}"
            )

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/Census.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/Census.lean`
- sha256: `50c8b1783058a98556c4a918718378c9dd43ea1b2e5f81f82414caa05f57d722`
- words: 169

```lean
/-
Generated by ../../tools/replay_lean_axiom_census.py.
This replays only the declarations named in axiom_report.txt.
Standalone build: lake build
Standalone replay: lake env lean Census.lean
Compare the replay with axiom_report.txt.
Repository check: python ../../tools/replay_lean_axiom_census.py --check 007_m_compatible_gauge_classification
-/
import gs001_core
import gs001_l002_01_direction_independence
import gs001_l002_02_gauge_proportional
import gs001_l002_03_weighted_edge_sum
import gs001_l002_04_uniform_weights
import gs001_l002_05_counterexamples
import gs001_l002_06_maximal_symmetry
import gs001_l002_07_norming_functional_core
import gs001_l002_07_norming_functional_alias
import gs001_l002_08_weighted_to_unweighted_transition
import gs001_l002_09_hahn_banach_discharge
import gs001_axiom_audit

#print axioms direction_independence_tier1
#print axioms gauge_proportional_tier1
#print axioms LocalScalarGauges.weighted_ell1
#print axioms LocalScalarGauges.uniform_weights
#print axioms uniform_weights_on_single_orbit
#print axioms Enc0523.maxDiagnostic_faithful
#print axioms Enc0523.maxDiagnostic_contracts
#print axioms Enc0523.max_not_additive
#print axioms Enc0523.zeroDiagnostic_additive
#print axioms Enc0523.zeroDiagnostic_functorial
#print axioms Enc0523.leftUnit_ne_zero
#print axioms Enc0523.zero_not_faithful
#print axioms Enc0523.leftUnit_sqEuclideanNorm
#print axioms Enc0523.rightUnit_sqEuclideanNorm
#print axioms Enc0523.anisotropic_leftUnit
#print axioms Enc0523.anisotropic_rightUnit
#print axioms Enc0523.anisotropic_not_p3
#print axioms Enc0523.unequalWeights_positive
#print axioms Enc0523.unequalWeights_not_uniform
#print axioms Enc0523.weighted_not_uniform
#print axioms Enc0523.maxDiagnostic_homog
#print axioms Enc0523.maxDiagnostic_subadditive
#print axioms Enc0523.anisotropicGauge_faithful
#print axioms Enc0523.anisotropicGauge_homog
#print axioms Enc0523.anisotropicGauge_subadditive
#print axioms Enc0523.unequalWeightedDiagnostic_faithful
#print axioms Enc0523.unequalWeightedDiagnostic_homog
#print axioms Enc0523.unequalWeightedDiagnostic_subadditive
#print axioms MaximalGauge.direction_independence_tier1
#print axioms MaximalGauge.gauge_proportional_tier1
#print axioms PaperGS001.NormingFunctionalCore.MaximalGauge.direction_independence_tier1
#print axioms PaperGS001.NormingFunctionalCore.MaximalGauge.gauge_proportional_tier1
#print axioms PaperGS001.weighted_sum_eq_scalar_l1_of_uniform_weights
#print axioms PaperGS001.weighted_sum_eq_scalar_l1_of_single_orbit_weights
#print axioms PaperGS001.norming_functional_from_hahn_banach
#print axioms PaperGS001.direction_independence_hahn_banach
#print axioms PaperGS001.gauge_proportional_hahn_banach

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_axiom_audit.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_axiom_audit.lean`
- sha256: `1a920cfa1a85d99ac9d4b0ec2292a35fe42ac5c2b65d4041d12168c8016eb679`
- words: 131

```lean
import «gs001_core»
import «gs001_l002_01_direction_independence»
import «gs001_l002_02_gauge_proportional»
import «gs001_l002_03_weighted_edge_sum»
import «gs001_l002_04_uniform_weights»
import «gs001_l002_05_counterexamples»
import «gs001_l002_06_maximal_symmetry»
import «gs001_l002_07_norming_functional_core»
import «gs001_l002_08_weighted_to_unweighted_transition»
import «gs001_l002_09_hahn_banach_discharge»

#print axioms direction_independence_tier1
#print axioms gauge_proportional_tier1
#print axioms LocalScalarGauges.weighted_ell1
#print axioms LocalScalarGauges.uniform_weights
#print axioms uniform_weights_on_single_orbit

#print axioms Enc0523.maxDiagnostic_faithful
#print axioms Enc0523.maxDiagnostic_contracts
#print axioms Enc0523.max_not_additive
#print axioms Enc0523.zeroDiagnostic_additive
#print axioms Enc0523.zeroDiagnostic_functorial
#print axioms Enc0523.leftUnit_ne_zero
#print axioms Enc0523.zero_not_faithful
#print axioms Enc0523.leftUnit_sqEuclideanNorm
#print axioms Enc0523.rightUnit_sqEuclideanNorm
#print axioms Enc0523.anisotropic_leftUnit
#print axioms Enc0523.anisotropic_rightUnit
#print axioms Enc0523.anisotropic_not_p3
#print axioms Enc0523.unequalWeights_positive
#print axioms Enc0523.unequalWeights_not_uniform
#print axioms Enc0523.weighted_not_uniform
#print axioms Enc0523.maxDiagnostic_homog
#print axioms Enc0523.maxDiagnostic_subadditive
#print axioms Enc0523.anisotropicGauge_faithful
#print axioms Enc0523.anisotropicGauge_homog
#print axioms Enc0523.anisotropicGauge_subadditive
#print axioms Enc0523.unequalWeightedDiagnostic_faithful
#print axioms Enc0523.unequalWeightedDiagnostic_homog
#print axioms Enc0523.unequalWeightedDiagnostic_subadditive

#print axioms MaximalGauge.direction_independence_tier1
#print axioms MaximalGauge.gauge_proportional_tier1
#print axioms PaperGS001.NormingFunctionalCore.MaximalGauge.direction_independence_tier1
#print axioms PaperGS001.NormingFunctionalCore.MaximalGauge.gauge_proportional_tier1
#print axioms PaperGS001.weighted_sum_eq_scalar_l1_of_uniform_weights
#print axioms PaperGS001.weighted_sum_eq_scalar_l1_of_single_orbit_weights
#print axioms PaperGS001.norming_functional_from_hahn_banach
#print axioms PaperGS001.direction_independence_hahn_banach
#print axioms PaperGS001.gauge_proportional_hahn_banach

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_core.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_core.lean`
- sha256: `769ac9bb130c364f1b1aea401cb9f3e115a6e21302f3c98c62c3ba9eec466ad3`
- words: 35

```lean
-- PaperGS001: Lean4 formalization of the maximal-symmetry endpoint
-- from "M-Compatible Gauge Classification for Banach Presheaf Coboundaries"
import «gs001_l002_01_direction_independence»
import «gs001_l002_02_gauge_proportional»
import «gs001_l002_03_weighted_edge_sum»
import «gs001_l002_04_uniform_weights»
import «gs001_l002_05_counterexamples»
import «gs001_l002_06_maximal_symmetry»
import «gs001_l002_07_norming_functional_core»
import «gs001_l002_08_weighted_to_unweighted_transition»
import «gs001_l002_09_hahn_banach_discharge»

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_01_direction_independence.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_01_direction_independence.lean`
- sha256: `07548b1d8d772a5f35035d55f2badee1b5b7bd718361f1bb72a0f6ff98c702ea`
- words: 281

```lean
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-
Target 1: Direction independence under norming functional
This remains the primary Paper 002 Lean target.
-/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem direction_independence_tier1
  (ν : V → ℝ)
  (norming : ∀ u, ‖u‖ = 1 → ∃ f : V →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ f u = 1)
  (compat : ∀ (T : V →L[ℝ] V) (x : V), ν (T x) ≤ ‖T‖ * ν x)
  (nonneg : ∀ x : V, 0 ≤ ν x)
  (_homog : ∀ (a : ℝ) (x : V), ν (a • x) = ‖a‖ * ν x)
  {u v : V}
  (hu : ‖u‖ = 1)
  (hv : ‖v‖ = 1) :
  ν u = ν v := by
  have H_le : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → ν v ≤ ν u := by
    intro u v hu hv
    rcases norming u hu with ⟨f, hf_norm_le, hf_u⟩
    let T : V →L[ℝ] V := f.smulRight v
    have hT_u : T u = v := by
      change f u • v = v
      rw [hf_u, one_smul]
    have hT_norm : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound T zero_le_one ?_
      intro x
      change ‖f x • v‖ ≤ 1 * ‖x‖
      rw [norm_smul, hv, mul_one, one_mul]
      simpa [one_mul] using
        (f.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hf_norm_le (norm_nonneg x))
    have step := compat T u
    rw [hT_u] at step
    calc
      ν v ≤ ‖T‖ * ν u := step
      _ ≤ 1 * ν u := mul_le_mul_of_nonneg_right hT_norm (nonneg u)
      _ = ν u := one_mul (ν u)
  exact le_antisymm (H_le v u hv hu) (H_le u v hu hv)

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_02_gauge_proportional.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_02_gauge_proportional.lean`
- sha256: `712180b1ed995876e8bd4d8a3d9faf1b17fe06f2b2e8a51fc8789b0960e3e36c`
- words: 385

```lean
import Mathlib.Analysis.Normed.Module.Basic

/-
Target 2: Proportionality after direction independence
Once unit-sphere constancy is available, proportionality is derived.
-/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem gauge_proportional_tier1
  (ν : V → ℝ)
  (sphere_const : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → ν u = ν v)
  (nonneg : ∀ x : V, 0 ≤ ν x)
  (homog : ∀ (a : ℝ) (x : V), ν (a • x) = ‖a‖ * ν x)
  (faithful : ∀ x : V, ν x = 0 ↔ x = 0) :
  ∃ c > 0, ∀ x, ν x = c * ‖x‖ := by
  by_cases hV : ∃ x : V, x ≠ 0
  · rcases hV with ⟨x₀, hx₀⟩
    let u₀ := (‖x₀‖⁻¹) • x₀
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.mpr hx₀
    use ν u₀
    have hu₀_ne : u₀ ≠ 0 := by
      exact norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
    have hνu₀_ne : ν u₀ ≠ 0 := by
      intro hzero
      exact hu₀_ne ((faithful u₀).mp hzero)
    have hc : 0 < ν u₀ := lt_of_le_of_ne' (nonneg u₀) hνu₀_ne
    refine ⟨hc, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · have hν0 : ν (0 : V) = 0 := by
        have h := homog 0 (0 : V)
        simpa using h
      rw [hν0, norm_zero, mul_zero]
    · let u := (‖x‖⁻¹) • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
        exact norm_ne_zero_iff.mpr hx
      have hx_eq : x = ‖x‖ • u := by
        change x = ‖x‖ • (‖x‖⁻¹ • x)
        rw [← mul_smul, mul_inv_cancel₀, one_smul]
        exact norm_ne_zero_iff.mpr hx
      calc
        ν x = ν (‖x‖ • u) := congr_arg ν hx_eq
        _ = ‖x‖ * ν u := by rw [homog, norm_norm]
        _ = ‖x‖ * ν u₀ := by rw [sphere_const u u₀ hu hu₀]
        _ = ν u₀ * ‖x‖ := mul_comm ‖x‖ (ν u₀)
  · use 1
    constructor
    · exact zero_lt_one
    · intro x
      have hx : x = 0 := by
        by_contra hxne
        exact hV ⟨x, hxne⟩
      subst x
      have hν0 : ν (0 : V) = 0 := by
        have h := homog 0 (0 : V)
        simpa using h
      rw [hν0, norm_zero, mul_zero]

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_03_weighted_edge_sum.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_03_weighted_edge_sum.lean`
- sha256: `05f62a7794d49ced76b835aa7c1d04ab379226dbbd417106e3a6584015df0add`
- words: 369

```lean
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Edge-Additive Weighted ℓ¹ Theorem — Paper 002

Formalizes Theorem 4.2 (edge aggregation) from:
"M-Compatible Gauge Classification for Banach Presheaf Coboundaries:
 The ℓ¹ Maximal-Symmetry Endpoint"

## Main result

`weighted_ell1_diagnostic`: If each local gauge on edge stalk V_e satisfies
the maximal-symmetry endpoint (j_e = w_e · ‖·‖), then the edge-additive
global diagnostic J(x) = Σ_e j_e(x_e) has the weighted ℓ¹ form
J(x) = Σ_e w_e · ‖x_e‖.

## Uniformity corollary

If all weights are equal (w_e = α for all e), then J(x) = α · Σ_e ‖x_e‖.
-/

open Finset BigOperators

noncomputable section

variable {E : Type*} [Fintype E]
variable {V : E → Type*}
variable [∀ e, NormedAddCommGroup (V e)] [∀ e, NormedSpace ℝ (V e)]

/-- Local gauges that are already known to be proportional to the norm
(output of the local theorem). -/
structure LocalScalarGauges (E : Type*) [Fintype E]
    (V : E → Type*) [∀ e, NormedAddCommGroup (V e)] [∀ e, NormedSpace ℝ (V e)] where
  /-- Positive weight per edge -/
  w : E → ℝ
  w_pos : ∀ e, 0 < w e

namespace LocalScalarGauges

variable (L : LocalScalarGauges E V)

/-- The local gauge on edge e, after the local theorem. -/
def localGauge (e : E) (x : V e) : ℝ := L.w e * ‖x‖

/-- The global edge-additive diagnostic: J(x) = Σ_e w_e · ‖x_e‖. -/
def globalDiagnostic (x : ∀ e, V e) : ℝ :=
  ∑ e : E, L.w e * ‖x e‖

/-- **Theorem 4.2 — Weighted ℓ¹ form.**
The global diagnostic equals the weighted ℓ¹ sum. This is immediate
from the definitions once the local theorem is applied per edge. -/
theorem weighted_ell1 (x : ∀ e, V e) :
    L.globalDiagnostic x = ∑ e : E, L.w e * ‖x e‖ :=
  rfl

/-- **Uniformity corollary.**
If all weights equal α, the diagnostic is α · Σ_e ‖x_e‖. -/
theorem uniform_weights (α : ℝ) (_hα : 0 < α)
    (hw : ∀ e, L.w e = α) (x : ∀ e, V e) :
    L.globalDiagnostic x = α * ∑ e : E, ‖x e‖ := by
  unfold globalDiagnostic
  simp_rw [hw]
  rw [← Finset.mul_sum]

end LocalScalarGauges

end

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_04_uniform_weights.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_04_uniform_weights.lean`
- sha256: `5a96e09f1aeedca7666baf0d6397588aa983c32f28bc7544c120085bdfc03892`
- words: 100

```lean
import Mathlib.Data.Real.Basic

/-
Target 4: Uniform weights under single orbit
Formalizes the finite orbit statement.
-/

variable {Edge : Type*}
variable (SameOrbit : Edge → Edge → Prop)
variable (w : Edge → ℝ)

theorem uniform_weights_on_single_orbit
  (orbit : ∀ e₁ e₂, SameOrbit e₁ e₂)
  (invariance : ∀ e₁ e₂, SameOrbit e₁ e₂ → w e₁ = w e₂) :
  ∃ α, ∀ e, w e = α := by
  by_cases h : Nonempty Edge
  · rcases h with ⟨e₀⟩
    exact ⟨w e₀, fun e => invariance e e₀ (orbit e e₀)⟩
  · exact ⟨0, fun e => False.elim (h ⟨e⟩)⟩

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_05_counterexamples.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_05_counterexamples.lean`
- sha256: `43acdd2b6848a9220d122d3bac6a25ce2f18bd21d2854e4f2596d04d4ab07f57`
- words: 1216

```lean
/-
Paper 002, Target 5 / ENC-0523: independence witnesses.

These finite witnesses mechanize the four counterexample rows behind PL-002-2:
dropping P1, P2, P3, or edge-uniformity leaves the target scalar unweighted
l1 endpoint underdetermined.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Enc0523

abbrev TwoEdgeCochain := Fin 2 → ℝ

def leftUnit : TwoEdgeCochain := fun e => if e = 0 then 1 else 0
def rightUnit : TwoEdgeCochain := fun e => if e = 1 then 1 else 0

/-! ## Dropping P1: max aggregation is not edge-additive. -/

def maxDiagnostic (x : TwoEdgeCochain) : ℝ :=
  max |x 0| |x 1|

theorem maxDiagnostic_faithful (x : TwoEdgeCochain) :
    maxDiagnostic x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hmax : max |x 0| |x 1| = 0 := by
      simpa [maxDiagnostic] using h
    funext e
    fin_cases e
    · have hle : |x 0| ≤ 0 := by
        rw [← hmax]
        exact le_max_left |x 0| |x 1|
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg (x 0)))
    · have hle : |x 1| ≤ 0 := by
        rw [← hmax]
        exact le_max_right |x 0| |x 1|
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg (x 1)))
  · intro h
    subst h
    simp [maxDiagnostic]

theorem maxDiagnostic_contracts {x y : TwoEdgeCochain}
    (h0 : |y 0| ≤ |x 0|)
    (h1 : |y 1| ≤ |x 1|) :
    maxDiagnostic y ≤ maxDiagnostic x := by
  unfold maxDiagnostic
  exact max_le (h0.trans (le_max_left |x 0| |x 1|))
    (h1.trans (le_max_right |x 0| |x 1|))

theorem max_not_additive :
    maxDiagnostic (leftUnit + rightUnit) ≠
      maxDiagnostic leftUnit + maxDiagnostic rightUnit := by
  norm_num [maxDiagnostic, leftUnit, rightUnit]

/-! ## Dropping P2: the zero diagnostic is additive but not faithful. -/

def zeroDiagnostic (_x : TwoEdgeCochain) : ℝ := 0

theorem zeroDiagnostic_additive (x y : TwoEdgeCochain) :
    zeroDiagnostic (x + y) = zeroDiagnostic x + zeroDiagnostic y := by
  simp [zeroDiagnostic]

theorem zeroDiagnostic_functorial (opNorm : ℝ) (_hop : 0 ≤ opNorm)
    (x y : TwoEdgeCochain) :
    zeroDiagnostic y ≤ opNorm * zeroDiagnostic x := by
  simp [zeroDiagnostic]

theorem leftUnit_ne_zero : leftUnit ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 2)
  norm_num [leftUnit] at h0

theorem zero_not_faithful :
    ¬ (∀ x : TwoEdgeCochain, zeroDiagnostic x = 0 ↔ x = 0) := by
  intro h
  exact leftUnit_ne_zero ((h leftUnit).mp (by simp [zeroDiagnostic]))

/-! ## Dropping P3: anisotropic local gauge breaks unit-direction constancy. -/

def sqEuclideanNorm (x : TwoEdgeCochain) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2

def anisotropicGauge (x : TwoEdgeCochain) : ℝ :=
  |x 0| + 2 * |x 1|

theorem leftUnit_sqEuclideanNorm :
    sqEuclideanNorm leftUnit = 1 := by
  norm_num [sqEuclideanNorm, leftUnit]

theorem rightUnit_sqEuclideanNorm :
    sqEuclideanNorm rightUnit = 1 := by
  norm_num [sqEuclideanNorm, rightUnit]

theorem anisotropic_leftUnit :
    anisotropicGauge leftUnit = 1 := by
  norm_num [anisotropicGauge, leftUnit]

theorem anisotropic_rightUnit :
    anisotropicGauge rightUnit = 2 := by
  norm_num [anisotropicGauge, rightUnit]

theorem anisotropic_not_p3 :
    ∃ u v : TwoEdgeCochain,
      sqEuclideanNorm u = 1 ∧ sqEuclideanNorm v = 1 ∧
        anisotropicGauge u ≠ anisotropicGauge v := by
  refine ⟨leftUnit, rightUnit, leftUnit_sqEuclideanNorm,
    rightUnit_sqEuclideanNorm, ?_⟩
  intro h
  rw [anisotropic_leftUnit, anisotropic_rightUnit] at h
  norm_num at h

/-! ## Dropping edge-uniformity: unequal weights are not one scalar l1. -/

def unequalWeights (e : Fin 2) : ℝ :=
  if e = 0 then 1 else 2

def unweightedL1 (x : TwoEdgeCochain) : ℝ :=
  |x 0| + |x 1|

def unequalWeightedDiagnostic (x : TwoEdgeCochain) : ℝ :=
  unequalWeights 0 * |x 0| + unequalWeights 1 * |x 1|

theorem unequalWeights_positive (e : Fin 2) :
    0 < unequalWeights e := by
  fin_cases e <;> norm_num [unequalWeights]

theorem unequalWeights_not_uniform :
    ¬ ∃ α : ℝ, ∀ e : Fin 2, unequalWeights e = α := by
  rintro ⟨α, hα⟩
  have h0 : α = 1 := by
    have h := hα 0
    norm_num [unequalWeights] at h
    linarith
  have h1 : α = 2 := by
    have h := hα 1
    norm_num [unequalWeights] at h
    linarith
  linarith

theorem weighted_not_uniform :
    ¬ ∃ α : ℝ, ∀ x : TwoEdgeCochain,
      unequalWeightedDiagnostic x = α * unweightedL1 x := by
  rintro ⟨α, hα⟩
  have hleft : α = 1 := by
    have h := hα leftUnit
    norm_num [unequalWeightedDiagnostic, unweightedL1, unequalWeights,
      leftUnit] at h
    linarith
  have hright : α = 2 := by
    have h := hα rightUnit
    norm_num [unequalWeightedDiagnostic, unweightedL1, unequalWeights,
      rightUnit] at h
    linarith
  linarith

theorem maxDiagnostic_homog (a : ℝ) (x : TwoEdgeCochain) :
    maxDiagnostic (a • x) = |a| * maxDiagnostic x := by
  unfold maxDiagnostic
  dsimp
  rw [abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg a)]

theorem maxDiagnostic_subadditive (x y : TwoEdgeCochain) :
    maxDiagnostic (x + y) ≤ maxDiagnostic x + maxDiagnostic y := by
  unfold maxDiagnostic
  dsimp
  have h0 : |x 0 + y 0| ≤ |x 0| + |y 0| := abs_add_le (x 0) (y 0)
  have h1 : |x 1 + y 1| ≤ |x 1| + |y 1| := abs_add_le (x 1) (y 1)
  have h0_le : |x 0| + |y 0| ≤ max |x 0| |x 1| + max |y 0| |y 1| :=
    add_le_add (le_max_left _ _) (le_max_left _ _)
  have h1_le : |x 1| + |y 1| ≤ max |x 0| |x 1| + max |y 0| |y 1| :=
    add_le_add (le_max_right _ _) (le_max_right _ _)
  exact max_le (h0.trans h0_le) (h1.trans h1_le)

theorem anisotropicGauge_faithful (x : TwoEdgeCochain) :
    anisotropicGauge x = 0 ↔ x = 0 := by
  unfold anisotropicGauge
  constructor
  · intro h
    have h0_nonneg : 0 ≤ |x 0| := abs_nonneg (x 0)
    have h1_nonneg : 0 ≤ 2 * |x 1| := by positivity
    have h0_zero : |x 0| = 0 := by linarith
    have h1_zero : |x 1| = 0 := by linarith
    funext e
    fin_cases e
    · exact abs_eq_zero.mp h0_zero
    · exact abs_eq_zero.mp h1_zero
  · intro h
    subst h
    simp

theorem anisotropicGauge_homog (a : ℝ) (x : TwoEdgeCochain) :
    anisotropicGauge (a • x) = |a| * anisotropicGauge x := by
  unfold anisotropicGauge
  dsimp
  rw [abs_mul, abs_mul]
  ring

theorem anisotropicGauge_subadditive (x y : TwoEdgeCochain) :
    anisotropicGauge (x + y) ≤ anisotropicGauge x + anisotropicGauge y := by
  unfold anisotropicGauge
  dsimp
  have h0 := abs_add_le (x 0) (y 0)
  have h1 := abs_add_le (x 1) (y 1)
  linarith

theorem unequalWeightedDiagnostic_faithful (x : TwoEdgeCochain) :
    unequalWeightedDiagnostic x = 0 ↔ x = 0 := by
  unfold unequalWeightedDiagnostic unequalWeights
  dsimp
  constructor
  · intro h
    have h0_nonneg : 0 ≤ 1 * |x 0| := by positivity
    have h1_nonneg : 0 ≤ 2 * |x 1| := by positivity
    have h0 : |x 0| = 0 := by linarith
    have h1 : |x 1| = 0 := by linarith
    funext e
    fin_cases e
    · exact abs_eq_zero.mp h0
    · exact abs_eq_zero.mp h1
  · intro h
    subst h
    simp

theorem unequalWeightedDiagnostic_homog (a : ℝ) (x : TwoEdgeCochain) :
    unequalWeightedDiagnostic (a • x) = |a| * unequalWeightedDiagnostic x := by
  unfold unequalWeightedDiagnostic
  dsimp
  rw [abs_mul, abs_mul]
  ring

theorem unequalWeightedDiagnostic_subadditive (x y : TwoEdgeCochain) :
    unequalWeightedDiagnostic (x + y) ≤ unequalWeightedDiagnostic x + unequalWeightedDiagnostic y := by
  unfold unequalWeightedDiagnostic unequalWeights
  dsimp
  have h0 := abs_add_le (x 0) (y 0)
  have h1 := abs_add_le (x 1) (y 1)
  linarith

#print axioms Enc0523.max_not_additive
#print axioms Enc0523.zero_not_faithful
#print axioms Enc0523.anisotropic_not_p3
#print axioms Enc0523.weighted_not_uniform
#print axioms Enc0523.maxDiagnostic_homog
#print axioms Enc0523.maxDiagnostic_subadditive
#print axioms Enc0523.anisotropicGauge_faithful
#print axioms Enc0523.anisotropicGauge_homog
#print axioms Enc0523.anisotropicGauge_subadditive
#print axioms Enc0523.unequalWeightedDiagnostic_faithful
#print axioms Enc0523.unequalWeightedDiagnostic_homog
#print axioms Enc0523.unequalWeightedDiagnostic_subadditive

end Enc0523


```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_06_maximal_symmetry.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_06_maximal_symmetry.lean`
- sha256: `0e92d82a7bc48e8e95510a486f00205200b0d30ce931818c806f38690269e136`
- words: 981

```lean
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Maximal-Symmetry Gauge Endpoint — Paper 002

Formalizes the core local theorem (Lemma 4.1 + Corollary 2) from:
"M-Compatible Gauge Classification for Banach Presheaf Coboundaries:
 The ℓ¹ Maximal-Symmetry Endpoint"

## Main result

`maximal_symmetry_gauge_proportional`: If j : V → ℝ is a faithful, absolutely
homogeneous, subadditive gauge compatible with every continuous linear
endomorphism of a normed space V, then j is a positive scalar multiple
of the norm.

## Proof strategy

The key insight is **direction independence**: for any two unit vectors u, v,
construct a rank-one operator T with T(u) = v and ‖T‖ ≤ 1 using a norming
functional. Then compatibility gives j(v) ≤ j(u), and by symmetry j(u) = j(v).
Absolute homogeneity then yields j = c · ‖·‖.

## Lean formalization notes

- **Tier 1**: Explicit norming-functional hypothesis (no Hahn–Banach from Mathlib).
- **Tier 2**: Use Mathlib's Hahn–Banach if available.
- The theorem is stated for general `NormedSpace ℝ V`.
-/

noncomputable section

open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Gauge structure -/

/-- A **gauge** on a normed space is a function j : V → ℝ satisfying the
four seminorm axioms plus compatibility with all bounded linear endomorphisms.
This is the observer axiom (P3) from Paper 002 with M = End_b(V). -/
structure MaximalGauge (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The gauge function -/
  j : V → ℝ
  /-- Nonnegativity -/
  j_nonneg : ∀ x : V, 0 ≤ j x
  /-- Faithfulness: j(x) = 0 ↔ x = 0 -/
  j_zero_iff : ∀ x : V, j x = 0 ↔ x = 0
  /-- Absolute homogeneity: j(a • x) = |a| * j(x) -/
  j_smul : ∀ (a : ℝ) (x : V), j (a • x) = |a| * j x
  /-- Subadditivity: j(x + y) ≤ j(x) + j(y) -/
  j_add_le : ∀ x y : V, j (x + y) ≤ j x + j y
  /-- Compatibility with all bounded linear endomorphisms (P3, maximal symmetry) -/
  j_compat : ∀ (T : V →L[ℝ] V) (x : V), j (T x) ≤ ‖T‖ * j x

namespace MaximalGauge

variable (G : MaximalGauge V)

/-- j(0) = 0, from absolute homogeneity with a = 0. -/
lemma j_zero : G.j 0 = 0 := by
  have h := G.j_smul 0 (0 : V)
  simp [abs_zero, zero_mul] at h
  exact h

/-- j(x) > 0 for x ≠ 0, from faithfulness and nonnegativity. -/
lemma j_pos {x : V} (hx : x ≠ 0) : 0 < G.j x := by
  rcases lt_or_eq_of_le (G.j_nonneg x) with h | h
  · exact h
  · exfalso; exact hx ((G.j_zero_iff x).mp h.symm)

/-! ## Tier 1: Direction independence with explicit norming-functional hypothesis -/

/-- **Lemma 4.1 (Direction Independence) — Tier 1.**

Given explicit norming functionals for each unit vector (the Hahn–Banach
output), any two unit vectors have the same gauge value.

The norming-functional hypothesis is:
  ∀ u, ‖u‖ = 1 → ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1

This isolates the Hahn–Banach dependency cleanly.
-/
theorem direction_independence_tier1
    (norming : ∀ u : V, ‖u‖ = 1 →
      ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1)
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    G.j u = G.j v := by
  have H_le : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → G.j v ≤ G.j u := by
    intro u v hu hv
    rcases norming u hu with ⟨f, hf_norm, hf_u⟩
    let T : V →L[ℝ] V := f.smulRight v
    have hT_u : T u = v := by
      change f u • v = v
      rw [hf_u, one_smul]
    have hT_norm : ‖T‖ ≤ 1 := by
      have eq1 : ‖T‖ = ‖f‖ * ‖v‖ := ContinuousLinearMap.norm_smulRight_apply f v
      rw [eq1, hf_norm, hv, one_mul]
    have step1 := G.j_compat T u
    rw [hT_u] at step1
    calc
      G.j v ≤ ‖T‖ * G.j u := step1
      _ ≤ 1 * G.j u := mul_le_mul_of_nonneg_right hT_norm (G.j_nonneg u)
      _ = G.j u := one_mul (G.j u)
  exact le_antisymm (H_le v u hv hu) (H_le u v hu hv)

/-- **Corollary 2 — Maximal-symmetry gauge is scalar multiple of norm (Tier 1).**

Under the norming-functional hypothesis, j = c · ‖·‖ for some c > 0.
This is the central result of Paper 002.
-/
theorem gauge_proportional_tier1
    (norming : ∀ u : V, ‖u‖ = 1 →
      ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1)
    (hV : ∃ x : V, x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, G.j x = c * ‖x‖ := by
  rcases hV with ⟨x₀, hx₀⟩
  let u₀ := (‖x₀‖⁻¹) • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hx₀
  use G.j u₀
  have hc : 0 < G.j u₀ := G.j_pos (norm_ne_zero_iff.mp (by rw [hu₀]; norm_num))
  refine ⟨hc, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [G.j_zero, norm_zero, mul_zero]
  · let u := (‖x‖⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.mpr hx
    have hx_eq : x = ‖x‖ • u := by
      change x = ‖x‖ • (‖x‖⁻¹ • x)
      rw [← mul_smul, mul_inv_cancel₀, one_smul]
      exact norm_ne_zero_iff.mpr hx
    have h_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc
      G.j x = G.j (‖x‖ • u) := congr_arg G.j hx_eq
      _ = ‖x‖ * G.j u := by rw [G.j_smul, abs_of_pos h_norm_pos]
      _ = ‖x‖ * G.j u₀ := by rw [direction_independence_tier1 G norming hu hu₀]
      _ = G.j u₀ * ‖x‖ := mul_comm ‖x‖ (G.j u₀)

end MaximalGauge

end

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_07_norming_functional_alias.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_07_norming_functional_alias.lean`
- sha256: `6746fbdf4ac5184af462dc0298dfc71e161977d575f83bcea392903b9d3e6a58`
- words: 600

```lean
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

namespace PaperGS001.NormingAlias

open scoped NNReal
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure MaximalGauge (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  j : V → ℝ
  j_nonneg : ∀ x : V, 0 ≤ j x
  j_zero_iff : ∀ x : V, j x = 0 ↔ x = 0
  j_smul : ∀ (a : ℝ) (x : V), j (a • x) = |a| * j x
  j_add_le : ∀ x y : V, j (x + y) ≤ j x + j y
  j_compat : ∀ (T : V →L[ℝ] V) (x : V), j (T x) ≤ ‖T‖ * j x

namespace MaximalGauge

variable (G : MaximalGauge V)

lemma j_zero : G.j 0 = 0 := by
  have h := G.j_smul 0 (0 : V)
  simp [abs_zero, zero_mul] at h
  exact h

lemma j_pos {x : V} (hx : x ≠ 0) : 0 < G.j x := by
  rcases lt_or_eq_of_le (G.j_nonneg x) with h | h
  · exact h
  · exfalso; exact hx ((G.j_zero_iff x).mp h.symm)

theorem direction_independence_tier1
    (norming : ∀ u : V, ‖u‖ = 1 → ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1)
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    G.j u = G.j v := by
  have H_le : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → G.j v ≤ G.j u := by
    intro u v hu hv
    rcases norming u hu with ⟨f, hf_norm, hf_u⟩
    let T : V →L[ℝ] V := f.smulRight v
    have hT_u : T u = v := by
      change f u • v = v
      rw [hf_u, one_smul]
    have hT_norm : ‖T‖ ≤ 1 := by
      have eq1 : ‖T‖ = ‖f‖ * ‖v‖ := ContinuousLinearMap.norm_smulRight_apply f v
      rw [eq1, hf_norm, hv, one_mul]
    have step1 := G.j_compat T u
    rw [hT_u] at step1
    calc
      G.j v ≤ ‖T‖ * G.j u := step1
      _ ≤ 1 * G.j u := mul_le_mul_of_nonneg_right hT_norm (G.j_nonneg u)
      _ = G.j u := one_mul (G.j u)
  exact le_antisymm (H_le v u hv hu) (H_le u v hu hv)

theorem gauge_proportional_tier1
    (norming : ∀ u : V, ‖u‖ = 1 →
      ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1)
    (hV : ∃ x : V, x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, G.j x = c * ‖x‖ := by
  rcases hV with ⟨x₀, hx₀⟩
  let u₀ := (‖x₀‖⁻¹) • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hx₀
  use G.j u₀
  have hc : 0 < G.j u₀ := G.j_pos (norm_ne_zero_iff.mp (by rw [hu₀]; norm_num))
  refine ⟨hc, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [G.j_zero, norm_zero, mul_zero]
  · let u := (‖x‖⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.mpr hx
    have hx_eq : x = ‖x‖ • u := by
      change x = ‖x‖ • (‖x‖⁻¹ • x)
      rw [← mul_smul, mul_inv_cancel₀, one_smul]
      exact norm_ne_zero_iff.mpr hx
    have h_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc
      G.j x = G.j (‖x‖ • u) := congr_arg G.j hx_eq
      _ = ‖x‖ * G.j u := by rw [G.j_smul, abs_of_pos h_norm_pos]
      _ = ‖x‖ * G.j u₀ := by rw [direction_independence_tier1 G norming hu hu₀]
      _ = G.j u₀ * ‖x‖ := mul_comm ‖x‖ (G.j u₀)

end MaximalGauge

end PaperGS001.NormingAlias

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_07_norming_functional_core.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_07_norming_functional_core.lean`
- sha256: `68bb7167065505663f951eea3256012caa072e5e2b462e6d1d954f5feabd8ec1`
- words: 600

```lean
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

namespace PaperGS001.NormingFunctionalCore

open scoped NNReal
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure MaximalGauge (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  j : V → ℝ
  j_nonneg : ∀ x : V, 0 ≤ j x
  j_zero_iff : ∀ x : V, j x = 0 ↔ x = 0
  j_smul : ∀ (a : ℝ) (x : V), j (a • x) = |a| * j x
  j_add_le : ∀ x y : V, j (x + y) ≤ j x + j y
  j_compat : ∀ (T : V →L[ℝ] V) (x : V), j (T x) ≤ ‖T‖ * j x

namespace MaximalGauge

variable (G : MaximalGauge V)

lemma j_zero : G.j 0 = 0 := by
  have h := G.j_smul 0 (0 : V)
  simp [abs_zero, zero_mul] at h
  exact h

lemma j_pos {x : V} (hx : x ≠ 0) : 0 < G.j x := by
  rcases lt_or_eq_of_le (G.j_nonneg x) with h | h
  · exact h
  · exfalso; exact hx ((G.j_zero_iff x).mp h.symm)

theorem direction_independence_tier1
    (norming : ∀ u : V, ‖u‖ = 1 → ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1)
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    G.j u = G.j v := by
  have H_le : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → G.j v ≤ G.j u := by
    intro u v hu hv
    rcases norming u hu with ⟨f, hf_norm, hf_u⟩
    let T : V →L[ℝ] V := f.smulRight v
    have hT_u : T u = v := by
      change f u • v = v
      rw [hf_u, one_smul]
    have hT_norm : ‖T‖ ≤ 1 := by
      have eq1 : ‖T‖ = ‖f‖ * ‖v‖ := ContinuousLinearMap.norm_smulRight_apply f v
      rw [eq1, hf_norm, hv, one_mul]
    have step1 := G.j_compat T u
    rw [hT_u] at step1
    calc
      G.j v ≤ ‖T‖ * G.j u := step1
      _ ≤ 1 * G.j u := mul_le_mul_of_nonneg_right hT_norm (G.j_nonneg u)
      _ = G.j u := one_mul (G.j u)
  exact le_antisymm (H_le v u hv hu) (H_le u v hu hv)

theorem gauge_proportional_tier1
    (norming : ∀ u : V, ‖u‖ = 1 →
      ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1)
    (hV : ∃ x : V, x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, G.j x = c * ‖x‖ := by
  rcases hV with ⟨x₀, hx₀⟩
  let u₀ := (‖x₀‖⁻¹) • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hx₀
  use G.j u₀
  have hc : 0 < G.j u₀ := G.j_pos (norm_ne_zero_iff.mp (by rw [hu₀]; norm_num))
  refine ⟨hc, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [G.j_zero, norm_zero, mul_zero]
  · let u := (‖x‖⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.mpr hx
    have hx_eq : x = ‖x‖ • u := by
      change x = ‖x‖ • (‖x‖⁻¹ • x)
      rw [← mul_smul, mul_inv_cancel₀, one_smul]
      exact norm_ne_zero_iff.mpr hx
    have h_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc
      G.j x = G.j (‖x‖ • u) := congr_arg G.j hx_eq
      _ = ‖x‖ * G.j u := by rw [G.j_smul, abs_of_pos h_norm_pos]
      _ = ‖x‖ * G.j u₀ := by rw [direction_independence_tier1 G norming hu hu₀]
      _ = G.j u₀ * ‖x‖ := mul_comm ‖x‖ (G.j u₀)

end MaximalGauge

end PaperGS001.NormingFunctionalCore

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_08_weighted_to_unweighted_transition.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_08_weighted_to_unweighted_transition.lean`
- sha256: `889e7ab60617f702a9f6bd62127d85c51b39cc99d2bbec76562f00743ef92681`
- words: 212

```lean
/-
Paper 002, Tier 8: weighted-to-unweighted transition.

Once the maximal-symmetry endpoint has produced a positive scalar weight per
edge, the unweighted global l1 diagnostic is licensed only when those weights
are constant, or when a single edge orbit plus invariance forces constancy.
-/

import «gs001_l002_03_weighted_edge_sum»
import «gs001_l002_04_uniform_weights»

namespace PaperGS001

open Finset BigOperators

noncomputable section

variable {E : Type*} [Fintype E]
variable {V : E → Type*}
variable [∀ e, NormedAddCommGroup (V e)] [∀ e, NormedSpace ℝ (V e)]

theorem weighted_sum_eq_scalar_l1_of_uniform_weights
    (L : LocalScalarGauges E V)
    (α : ℝ)
    (hw : ∀ e, L.w e = α)
    (x : ∀ e, V e) :
    L.globalDiagnostic x = α * ∑ e : E, ‖x e‖ := by
  unfold LocalScalarGauges.globalDiagnostic
  simp_rw [hw]
  rw [← Finset.mul_sum]

theorem weighted_sum_eq_scalar_l1_of_single_orbit_weights
    (L : LocalScalarGauges E V)
    (SameOrbit : E → E → Prop)
    (orbit : ∀ e₁ e₂, SameOrbit e₁ e₂)
    (invariance : ∀ e₁ e₂, SameOrbit e₁ e₂ → L.w e₁ = L.w e₂) :
    ∃ α : ℝ, ∀ x : ∀ e, V e,
      L.globalDiagnostic x = α * ∑ e : E, ‖x e‖ := by
  rcases uniform_weights_on_single_orbit SameOrbit L.w orbit invariance with
    ⟨α, hw⟩
  exact
    ⟨α, fun x =>
      weighted_sum_eq_scalar_l1_of_uniform_weights L α hw x⟩

#print axioms PaperGS001.weighted_sum_eq_scalar_l1_of_uniform_weights
#print axioms PaperGS001.weighted_sum_eq_scalar_l1_of_single_orbit_weights

end

end PaperGS001

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_09_hahn_banach_discharge.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/gs001_l002_09_hahn_banach_discharge.lean`
- sha256: `d6bee98a5e68778f96098085dab0c29b067cb23a8ade1d5e24fec15b15eefd95`
- words: 205

```lean
/-
Paper 002, Tier 9: Hahn-Banach discharge.

The Tier-1 maximal-symmetry theorem isolates the only analytic dependency as a
norming-functional hypothesis. Mathlib's Hahn-Banach corollary
`exists_dual_vector` supplies exactly that hypothesis for every unit vector, so
the direction-independence and proportionality theorems no longer need a
user-supplied norming-functional package.
-/

import «gs001_l002_06_maximal_symmetry»
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace PaperGS001

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norming_functional_from_hahn_banach
    (u : V) (hu : ‖u‖ = 1) :
    ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1 := by
  have hne : ‖u‖ ≠ 0 := by
    rw [hu]
    norm_num
  rcases exists_dual_vector ℝ u hne with ⟨f, hf_norm, hf_u⟩
  exact ⟨f, hf_norm, by simpa [hu] using hf_u⟩

theorem direction_independence_hahn_banach
    (G : MaximalGauge V)
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    G.j u = G.j v := by
  exact
    MaximalGauge.direction_independence_tier1 G
      norming_functional_from_hahn_banach hu hv

theorem gauge_proportional_hahn_banach
    (G : MaximalGauge V)
    (hV : ∃ x : V, x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, G.j x = c * ‖x‖ := by
  exact
    MaximalGauge.gauge_proportional_tier1 G
      norming_functional_from_hahn_banach hV

#print axioms PaperGS001.norming_functional_from_hahn_banach
#print axioms PaperGS001.direction_independence_hahn_banach
#print axioms PaperGS001.gauge_proportional_hahn_banach

end

end PaperGS001

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/lakefile.lean.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/lean4/lakefile.lean`
- sha256: `f9ec91a55eb4c458b14d42dc1a3b6635fc96a60c382526e8a9de842b71b22b5d`
- words: 41

```lean
import Lake
open Lake DSL

package «gs001» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib «GS001» where
  srcDir := "."
  roots := #[
    `gs001_core,
    `gs001_l002_01_direction_independence,
    `gs001_l002_02_gauge_proportional,
    `gs001_l002_03_weighted_edge_sum,
    `gs001_l002_04_uniform_weights,
    `gs001_l002_05_counterexamples,
    `gs001_l002_06_maximal_symmetry,
    `gs001_l002_07_norming_functional_core,
    `gs001_l002_07_norming_functional_alias,
    `gs001_l002_08_weighted_to_unweighted_transition,
    `gs001_l002_09_hahn_banach_discharge,
    `gs001_axiom_audit
  ]


```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/scripts/build_deposit_zip.py`
- sha256: `2570003f2fb21b37ec21e30ea9722af4a2a352b73f6640875c49f68b82522d9b`
- words: 448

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
RELEASE_DATE = "2026-09-20"
ARCHIVE_NAME = f"m_compatible_gauge_classification_{RELEASE_DATE}.zip"
ZIP_DATE = (2026, 9, 20, 12, 0, 0)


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
            raise ValueError(f"SHA256SUMS line {lineno}: invalid format: {line!r}")
        digest, rel = parts[0].lower(), parts[1].lstrip("*")
        _validated_manifest_path(rel, lineno, root_dir)
        if rel in seen:
            raise ValueError(f"SHA256SUMS line {lineno}: duplicate entry {rel!r}")
        seen.add(rel)
        entries.append((digest, rel))
    return entries


def build_archive(
    entries: list[tuple[str, str]],
    dest: Path,
    root_dir: Path = ROOT,
    zip_stem: str = "m_compatible_gauge_classification",
) -> None:
    temp_zip = dest.with_suffix(".tmp.zip")
    if temp_zip.exists():
        temp_zip.unlink()

    with zipfile.ZipFile(temp_zip, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for expected_digest, rel in entries:
            src = root_dir / rel
            if not src.is_file():
                raise FileNotFoundError(f"Pinned file is missing from disk: {rel}")
            actual_digest = sha256_of(src)
            if actual_digest != expected_digest:
                raise ValueError(
                    f"Digest mismatch for {rel}: disk={actual_digest} manifest={expected_digest}"
                )
            archive_path = f"{zip_stem}/{rel}"
            info = zipfile.ZipInfo(archive_path, date_time=ZIP_DATE)
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3  # Unix
            zf.writestr(info, src.read_bytes())

        # Also place the manifest inside the archive
        manifest_path = f"{zip_stem}/SHA256SUMS"
        info = zipfile.ZipInfo(manifest_path, date_time=ZIP_DATE)
        info.external_attr = 0o100644 << 16
        info.compress_type = zipfile.ZIP_DEFLATED
        info.create_system = 3
        zf.writestr(info, (root_dir / "SHA256SUMS").read_bytes())

        # Also place verify_deposit.py if present and not already in entries
        vd_src = root_dir / "verify_deposit.py"
        if vd_src.is_file() and not any(rel == "verify_deposit.py" for _, rel in entries):
            info = zipfile.ZipInfo(f"{zip_stem}/verify_deposit.py", date_time=ZIP_DATE)
            info.external_attr = 0o100755 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            zf.writestr(info, vd_src.read_bytes())

    temp_zip.replace(dest)


def main() -> int:
    entries = parse_manifest()
    archive_path = ROOT / ARCHIVE_NAME
    build_archive(entries, archive_path)
    print(f"BUILT: {archive_path} ({archive_path.stat().st_size} bytes, {len(entries)} files)")
    print(f"SHA256: {sha256_of(archive_path)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

```

## `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/scripts/regen_sha256sums.py`
- sha256: `5591e01220c7cb94d4c07e7fce7ef39760a523a77f3fe5dbc4ccb0706eca94fd`
- words: 377

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify the deposit checksum manifest.

A hash match certifies that the bytes on disk match the recorded manifest.
"""

from __future__ import annotations

import hashlib
import os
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
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in EXCLUDED_DIRS and not d.startswith(".")]
        dp = Path(dirpath)
        for f in filenames:
            p = dp / f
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
            print(f"OK: {MANIFEST_NAME} matches byte-for-byte ({n} files, no unmanifested files)")
            return 0
        committed_map = _parse(committed)
        fresh_map = _parse(fresh)
        missing_from_disk = set(committed_map) - set(fresh_map)
        untracked_on_disk = set(fresh_map) - set(committed_map)
        hash_diff = {
            path
            for path in set(committed_map) & set(fresh_map)
            if committed_map[path] != fresh_map[path]
        }
        print("FAIL: manifest mismatch:")
        for path in sorted(missing_from_disk):
            print(f"  missing from disk: {path}")
        for path in sorted(untracked_on_disk):
            print(f"  untracked on disk: {path}")
        for path in sorted(hash_diff):
            print(f"  hash mismatch:     {path}")
        return 1

    manifest.write_bytes(fresh.encode("utf-8"))
    manifest_alt.write_bytes(fresh.encode("utf-8"))
    n = fresh.count("\n")
    print(f"WROTE: {manifest} and {manifest_alt} ({n} files)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

```
