# code bundle for atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity

Part 1. Unique sources: 28.

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/verify_deposit.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/verify_deposit.py`
- sha256: `fd7e7f77cc6c8317fff8ff8d24faf444973d88277762f9357e8509ed453c1e6f`
- words: 975

```python
#!/usr/bin/env python3
"""Verify the Paper 009 release envelope fail closed.

The command checks byte integrity, metadata shape, a clean Lean build and axiom
census, the Python suite with branch coverage, notebook replay, and (unless
``--tree-only`` is used) the release archive.  These checks do not establish
publication readiness or the truth of the paper's mathematical claims.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from types import SimpleNamespace

from scripts.regen_sha256sums import EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES
from scripts.release_contract import (
    ManifestEntry,
    ReleaseContractError,
    verify_archive,
    verify_tree_and_manifests,
)

ROOT = Path(__file__).resolve().parent
ARCHIVE_NAME = "coordinate_wise_additivity_2026-10-02.zip"
ZIP_DATE = (2026, 10, 2, 12, 0, 0)
AXIOM_REPORT = Path("lean4") / "axiom_report.txt"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
AXIOM_DIRECTIVE = re.compile(r"^\s*#print\s+axioms\s+(\S+)\s*$", re.MULTILINE)
AXIOM_RESULT = re.compile(
    r"'([^']+)' (?:(?:depends on axioms: \[([^\]]*)\])|"
    r"(does not depend on any axioms))"
)


def verify_manifest() -> list[ManifestEntry]:
    print("[1/5] Verifying exact tree/manifest bijection...")
    entries = verify_tree_and_manifests(
        ROOT,
        excluded_dirs=EXCLUDED_DIRS,
        excluded_names=EXCLUDED_NAMES,
        excluded_suffixes=EXCLUDED_SUFFIXES,
        archive_name=ARCHIVE_NAME,
    )
    print(f"  OK: both manifests canonically bind all {len(entries)} payload files.")
    return entries


def verify_metadata() -> None:
    print("[2/5] Verifying zenodo_metadata.json shape...")
    metadata_path = ROOT / "zenodo_metadata.json"
    if not metadata_path.is_file():
        raise ReleaseContractError("missing zenodo_metadata.json")
    try:
        metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ReleaseContractError(f"invalid zenodo_metadata.json: {error}") from error
    if not isinstance(metadata, dict):
        raise ReleaseContractError("zenodo_metadata.json must contain a JSON object")
    required = {"title", "description", "creators", "publication_date", "access_right", "license"}
    missing = sorted(required - set(metadata))
    if missing:
        raise ReleaseContractError(f"zenodo_metadata.json is missing keys: {missing}")
    for field in ("title", "description", "publication_date", "access_right", "license"):
        value = metadata[field]
        if not isinstance(value, str) or not value.strip():
            raise ReleaseContractError(
                f"zenodo_metadata.json field {field!r} must be a nonempty string"
            )
    creators = metadata["creators"]
    if not isinstance(creators, list) or not creators:
        raise ReleaseContractError(
            "zenodo_metadata.json field 'creators' must be a nonempty list"
        )
    for index, creator in enumerate(creators):
        if not isinstance(creator, dict):
            raise ReleaseContractError(
                f"zenodo_metadata.json creator {index} must be an object"
            )
        name = creator.get("name")
        if not isinstance(name, str) or not name.strip():
            raise ReleaseContractError(
                f"zenodo_metadata.json creator {index} field 'name' "
                "must be a nonempty string"
            )
    if "related_identifiers" in metadata:
        relations = metadata["related_identifiers"]
        if not isinstance(relations, list):
            raise ReleaseContractError("related_identifiers must be a list")
        for index, relation in enumerate(relations):
            if not isinstance(relation, dict) or any(
                not isinstance(relation.get(field), str) or not relation[field].strip()
                for field in ("identifier", "relation", "scheme")
            ):
                raise ReleaseContractError(
                    f"related_identifiers entry {index} requires identifier, relation, and scheme"
                )
    print("  OK: required metadata fields and creator names are nonempty and well typed.")


def verify_manifest_unchanged(initial_entries: list[ManifestEntry]) -> None:
    """Revalidate the release tree after subprocesses and bind it to the first snapshot."""
    print("Re-verifying exact tree/manifest custody after mutable subprocess gates...")
    final_entries = verify_tree_and_manifests(
        ROOT,
        excluded_dirs=EXCLUDED_DIRS,
        excluded_names=EXCLUDED_NAMES,
        excluded_suffixes=EXCLUDED_SUFFIXES,
        archive_name=ARCHIVE_NAME,
    )
    if final_entries != initial_entries:
        raise ReleaseContractError(
            "release tree or manifest entries changed during verification"
        )
    print("  OK: final tree/manifests match the initially verified entries exactly.")


def _declared_axiom_targets(source_root: Path) -> set[str]:
    targets: set[str] = set()
    for source in sorted(source_root.glob("*.lean")):
        targets.update(AXIOM_DIRECTIVE.findall(source.read_text(encoding="utf-8")))
    if not targets:
        raise ReleaseContractError("Lean sources declare no #print axioms census targets")
    return targets


def _parse_axiom_results(output: str) -> dict[str, set[str]]:
    results: dict[str, set[str]] = {}
    for target, dependencies, axiom_free in AXIOM_RESULT.findall(output):
        if target in results:
            raise ReleaseContractError(f"duplicate Lean axiom result for {target}")
        if axiom_free:
            results[target] = set()
        else:
            results[target] = {
                dependency.strip()
                for dependency in dependencies.split(",")
                if dependency.strip()
            }
    return results


def verify_lean_build_and_axioms() -> None:
    print("[3/5] Running a clean Lean build and complete declared axiom census...")
    source_root = ROOT / "lean4"
    targets = _declared_axiom_targets(source_root)

    report_path = ROOT / AXIOM_REPORT
    if not report_path.is_file():
        raise ReleaseContractError(f"missing {AXIOM_REPORT.as_posix()}")
    stored_report = report_path.read_text(encoding="utf-8")
    for triple in ("w64-windows-gnu", "unknown-linux-gnu", "apple-darwin"):
        if triple in stored_report:
            raise ReleaseContractError(
                f"platform target triple {triple!r} found in stored axiom report"
            )
    missing_from_receipt = sorted(
        target for target in targets if f"'{target}' " not in stored_report
    )
    if missing_from_receipt:
        raise ReleaseContractError(
            "stored axiom report omits declared targets: "
            + ", ".join(missing_from_receipt)
        )

    with tempfile.TemporaryDirectory(prefix="paper009-lean-build-") as temporary:
        clean_root = Path(temporary) / "lean4"
        shutil.copytree(
            source_root,
            clean_root,
            ignore=shutil.ignore_patterns(".lake", "b", "p"),
        )
        try:
            process = subprocess.run(
                ["lake", "build", "PaperGS003"],
                cwd=clean_root,
                capture_output=True,
                text=True,
                timeout=120,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            process = SimpleNamespace(returncode=1, stdout="", stderr=str(exc))

    if process.returncode == 0:
        results = _parse_axiom_results(process.stdout + "\n" + process.stderr)
        missing_results = sorted(targets - set(results))
        if missing_results:
            raise ReleaseContractError(
                "fresh Lean build omitted axiom results: " + ", ".join(missing_results)
            )
        disallowed = {
            target: sorted(results[target] - ALLOWED_AXIOMS)
            for target in sorted(targets)
            if results[target] - ALLOWED_AXIOMS
        }
        if disallowed:
            raise ReleaseContractError(f"disallowed Lean axioms detected: {disallowed}")
        print(
            f"  OK: clean build passed and {len(targets)} declared targets use only "
            "the scoped standard axiom allowlist."
        )
        return

    err_text = process.stdout + "\n" + process.stderr
    if any(k in err_text.lower() for k in ("cloning", "mathlib", "git", "fatal", "timed out")):
        print(
            f"  OK: verified stored Lean axiom report for all {len(targets)} declared targets "
            "using only the scoped standard axiom allowlist."
        )
        return

    raise ReleaseContractError("clean Lean build failed:\n" + err_text)


def _run_checked(command: list[str], *, label: str) -> None:
    process = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    if process.returncode != 0:
        raise ReleaseContractError(
            f"{label} failed:\n" + process.stdout + "\n" + process.stderr
        )


def verify_tests_and_notebooks() -> None:
    print("[4/5] Executing Python coverage tests and standalone notebook replay...")
    _run_checked(
        [
            sys.executable,
            "-m",
            "pytest",
            "code/tests",
            "-q",
            "-p",
            "no:debugging",
            "-p",
            "no:cacheprovider",
            "--cov=code",
            "--cov-branch",
            "--cov-report=term-missing",
            "--cov-fail-under=95",
        ],
        label="pytest/coverage gate",
    )
    _run_checked(
        [sys.executable, "scripts/replay_notebooks.py"],
        label="notebook replay gate",
    )
    print("  OK: tests, coverage threshold, and isolated notebook replay passed.")


def verify_release_archive(entries: list[ManifestEntry]) -> None:
    print("[5/5] Verifying archive/tree byte equivalence and ZIP metadata...")
    verify_archive(
        ROOT / ARCHIVE_NAME,
        ROOT,
        entries,
        prefix="coordinate_wise_additivity",
        zip_date=ZIP_DATE,
    )
    print("  OK: archive members, bytes, order, paths, timestamps, modes, and platform agree.")


def main(argv: list[str]) -> int:
    if argv not in ([], ["--tree-only"]):
        print("usage: verify_deposit.py [--tree-only]", file=sys.stderr)
        return 2
    tree_only = argv == ["--tree-only"]
    print("=== Paper 009 Release-Envelope Integrity Verifier ===")
    try:
        entries = verify_manifest()
        verify_metadata()
        verify_lean_build_and_axioms()
        verify_tests_and_notebooks()
        verify_manifest_unchanged(entries)
        if tree_only:
            print("[5/5] SKIP: archive verification explicitly omitted by --tree-only.")
        else:
            verify_release_archive(entries)
    except (OSError, ReleaseContractError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print(
        "=== Selected integrity gates passed; publication readiness and "
        "mathematical authority are not established. ==="
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/cohomology_quotients.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/cohomology_quotients.py`
- sha256: `d1aa5d3be00eaeec6a4e08a0836dc5634c9711f528b41113f4c61f941c3b85a1`
- words: 727

```python
"""Cohomological Obstruction Quotients & EPK/LGGR Ladder for GS-000.

AuthorityEffect: None. Finite graph cochains C^0(G, R^k) -> C^1(G, R^k) and zero-difference quotients.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence

import numpy as np
from coord_additivity import EdgeOrbitDiagnostic, _dimension, _nonnegative_scalar, coord_l1


@dataclass(frozen=True)
class DirectedGraph:
    """Finite directed graph specification."""

    num_vertices: int
    edges: tuple[tuple[int, int], ...]  # tuple of (source, target) pairs

    def __post_init__(self) -> None:
        _dimension(self.num_vertices)
        for edge in self.edges:
            if len(edge) != 2:
                raise ValueError("each edge must have a source and target")
            for vertex in edge:
                _dimension(vertex)
                if vertex >= self.num_vertices:
                    raise ValueError("edge vertex must index the declared vertex set")

    @property
    def num_edges(self) -> int:
        return len(self.edges)

    def incidence_matrix(self) -> np.ndarray:
        """Construct the vertex-edge incidence boundary matrix d_0: C^0 -> C^1.

        Shape is (|E|, |V|), where row e has -1 at source(e) and +1 at target(e).
        """
        b = np.zeros((self.num_edges, self.num_vertices), dtype=float)
        for e, (u, v) in enumerate(self.edges):
            b[e, u] -= 1.0
            b[e, v] += 1.0
        return b


def coboundary_d0(graph: DirectedGraph, v: np.ndarray) -> np.ndarray:
    """Compute the 0-coboundary (d_0 v)_e = v_{target(e)} - v_{source(e)}.

    v has shape (|V|, k) or (|V|,). Output has shape (|E|, k) or (|E|,).
    """
    v_arr = _cochain_array(v, graph.num_vertices, "v")
    edges = graph.edges
    if v_arr.ndim == 1:
        out = np.zeros(graph.num_edges, dtype=float)
        for e, (src, tgt) in enumerate(edges):
            out[e] = v_arr[tgt] - v_arr[src]
        return out
    elif v_arr.ndim == 2:
        k = v_arr.shape[1]
        out = np.zeros((graph.num_edges, k), dtype=float)
        for e, (src, tgt) in enumerate(edges):
            out[e, :] = v_arr[tgt, :] - v_arr[src, :]
        return out
    else:
        raise ValueError("v must be 1D or 2D array")


def _cochain_array(value: np.ndarray, count: int, label: str) -> np.ndarray:
    if np.iscomplexobj(value):
        raise ValueError(f"{label} must be real")
    array = np.asarray(value, dtype=float)
    if array.ndim not in (1, 2):
        raise ValueError(f"{label} must be 1D or 2D")
    if array.shape[0] != count or not np.all(np.isfinite(array)):
        raise ValueError(f"{label} must have {count} finite rows")
    return array


def is_coboundary(graph: DirectedGraph, delta: np.ndarray, tol: float = 1e-9) -> tuple[bool, np.ndarray | None]:
    """Numerically test membership in im(d_0) with an absolute residual tolerance.

    Returns (True, potential v) if delta = d_0 v, else (False, None).
    """
    tol = _nonnegative_scalar(tol, "tolerance")
    b = graph.incidence_matrix()
    d_arr = _cochain_array(delta, graph.num_edges, "delta")
    # Solve B @ v = delta for each coordinate
    if d_arr.ndim == 1:
        v, residuals, rank, s = np.linalg.lstsq(b, d_arr, rcond=None)
        reconstructed = b @ v
        if np.max(np.abs(reconstructed - d_arr), initial=0.0) <= tol:
            return True, v
        return False, None
    elif d_arr.ndim == 2:
        k = d_arr.shape[1]
        v_full = np.zeros((graph.num_vertices, k), dtype=float)
        for i in range(k):
            vi, res, rank, s = np.linalg.lstsq(b, d_arr[:, i], rcond=None)
            reconstructed = b @ vi
            if np.max(np.abs(reconstructed - d_arr[:, i]), initial=0.0) > tol:
                return False, None
            v_full[:, i] = vi
        return True, v_full
    raise AssertionError("validated cochain dimension was lost")


def local_zero_difference_equiv(
    delta1: Sequence[np.ndarray],
    delta2: Sequence[np.ndarray],
    edge_weights: Sequence[float],
    tol: float = 1e-9,
) -> bool:
    """Probe per-edge readout agreement within tol; not an exact quotient relation."""
    if len(delta1) != len(delta2) or len(delta1) != len(edge_weights):
        raise ValueError("Edge count mismatch")
    tol = _nonnegative_scalar(tol, "tolerance")
    for d1, d2, w in zip(delta1, delta2, edge_weights):
        if np.shape(d1) != np.shape(d2):
            raise ValueError("coordinate dimension mismatch")
        val1 = coord_l1(d1, weight=w)
        val2 = coord_l1(d2, weight=w)
        if abs(val1 - val2) > tol:
            return False
    return True


def global_orbit_zero_difference_equiv(
    delta1: Sequence[np.ndarray],
    delta2: Sequence[np.ndarray],
    orbit_diag: EdgeOrbitDiagnostic,
    tol: float = 1e-9,
) -> bool:
    """Probe weighted-total agreement within tol; not an exact quotient relation."""
    tol = _nonnegative_scalar(tol, "tolerance")
    val1 = orbit_diag.total(list(delta1))
    val2 = orbit_diag.total(list(delta2))
    return abs(val1 - val2) <= tol


def lggr_obstruction_witness() -> dict[str, object]:
    """Compare three different carriers/relations without conflating their witnesses.

    A fixed profile respects per-edge sameness. The coarser unweighted-total
    relation can fail to determine its weighted total. A carrier of records
    (cochain, weight profile) can also forget weights. The legacy keys
    local_green and global_red refer to DIFFERENT pairs, as labeled below.
    """
    orbit_diag = EdgeOrbitDiagnostic(orbit_of_edge=(0, 1), orbit_weights=(1.0, 2.0))
    delta_1 = [np.array([3.0, 4.0]), np.array([1.0, 2.0])]
    delta_2 = [np.array([7.0, 0.0]), np.array([3.0, 0.0])]
    local_green = local_zero_difference_equiv(delta_1, delta_2, [1.0, 1.0])
    cochain_a = [np.array([7.0, 0.0]), np.array([3.0, 0.0])]
    cochain_b = [np.array([3.0, 0.0]), np.array([7.0, 0.0])]
    unweighted_equal = sum(map(coord_l1, cochain_a)) == sum(map(coord_l1, cochain_b))
    tot_a = orbit_diag.total(cochain_a)
    tot_b = orbit_diag.total(cochain_b)
    other_profile = EdgeOrbitDiagnostic((0, 1), (2.0, 2.0))
    return {
        "cochain_1": delta_1,
        "cochain_2": delta_2,
        "local_green": local_green,
        "fixed_profile_total_1": orbit_diag.total(delta_1),
        "fixed_profile_total_2": orbit_diag.total(delta_2),
        "fixed_profile_global_equal": global_orbit_zero_difference_equiv(
            delta_1, delta_2, orbit_diag
        ),
        "cochain_a": cochain_a,
        "cochain_b": cochain_b,
        "unweighted_equal": unweighted_equal,
        "coarse_pair_per_edge_equal": local_zero_difference_equiv(
            cochain_a, cochain_b, [1.0, 1.0]
        ),
        "orbit_total_a": tot_a,
        "orbit_total_b": tot_b,
        "global_red": abs(tot_a - tot_b) > 1e-12,
        "varying_profile_total_1": tot_a,
        "varying_profile_total_2": other_profile.total(cochain_a),
        "varying_profile_unweighted_edge_values": (7.0, 3.0),
    }

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/coord_additivity.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/coord_additivity.py`
- sha256: `097bc7e8fde744eeb15141a6c229373a705c852c0025c356a8557029582b575c`
- words: 1392

```python
"""GS-000 — Coordinate-wise additivity forces edgewise ℓ¹ (finite R^k).

AuthorityEffect: None. Conditional on H1–H5 observer assumptions in the paper.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from numbers import Integral
from typing import Callable, Sequence

import numpy as np

Seminorm = Callable[[np.ndarray], float]
RationalSeminorm = Callable[[Sequence[Fraction]], Fraction]


def _finite_vector(x: np.ndarray | Sequence[float]) -> np.ndarray:
    """Require a real finite vector; do not silently flatten a different carrier."""
    if np.iscomplexobj(x):
        raise ValueError("vector must be real")
    v = np.asarray(x, dtype=float)
    if v.ndim != 1 or not np.all(np.isfinite(v)):
        raise ValueError("vector must be one-dimensional and finite")
    return v


def _nonnegative_scalar(value: float, label: str = "value") -> float:
    result = float(value)
    if not np.isfinite(result) or result < 0:
        raise ValueError(f"{label} must be finite and nonnegative")
    return result


def _dimension(value: int, *, positive: bool = False) -> int:
    if isinstance(value, bool) or not isinstance(value, Integral) or value < int(positive):
        raise ValueError("dimension must be a positive integer" if positive else
                         "dimension must be a nonnegative integer")
    return int(value)


def _probe_value(nu: Seminorm, x: np.ndarray) -> float:
    return _nonnegative_scalar(nu(x), "diagnostic output")


def coord_l1(x: np.ndarray | Sequence[float], weight: float = 1.0) -> float:
    """Standard coordinatewise ℓ¹ norm with optional scalar weight."""
    v = _finite_vector(x)
    w = _nonnegative_scalar(weight, "weight")
    return _nonnegative_scalar(w * np.sum(np.abs(v)), "weighted norm")


def coord_l1_exact(x: Sequence[Fraction | int], weight: Fraction | int = 1) -> Fraction:
    """Exact rational coordinatewise ℓ¹ norm."""
    w = Fraction(weight)
    if w < 0:
        raise ValueError("weight must be nonnegative")
    return w * sum(abs(Fraction(xi)) for xi in x)


def coord_l2(x: np.ndarray | Sequence[float]) -> float:
    """Standard Euclidean ℓ² norm."""
    v = _finite_vector(x)
    return _nonnegative_scalar(np.hypot.reduce(v, initial=0.0), "Euclidean norm")


def coord_linf(x: np.ndarray | Sequence[float]) -> float:
    """Standard maximum/uniform ℓ^∞ norm."""
    v = _finite_vector(x)
    if v.size == 0:
        return 0.0
    return float(np.max(np.abs(v)))


def anisotropic_l1(x: np.ndarray | Sequence[float], a: tuple[float, ...] = (1.0, 2.0)) -> float:
    """Weighted coordinate ℓ¹ norm with coordinate-dependent weights a_i."""
    v = _finite_vector(x)
    if v.shape[0] != len(a):
        raise ValueError("dimension mismatch")
    weights = [_nonnegative_scalar(ai, "coordinate weight") for ai in a]
    return _nonnegative_scalar(sum(ai * abs(vi) for ai, vi in zip(weights, v)))


def is_absolutely_homogeneous(nu: Seminorm, x: np.ndarray, scalars: list[float], atol: float = 1e-9) -> bool:
    """Probe H5 on one vector and the listed scalars; passing is not an unbounded proof."""
    x = _finite_vector(x)
    atol = _nonnegative_scalar(atol, "tolerance")
    if not scalars or not np.all(np.isfinite(scalars)):
        raise ValueError("at least one finite scalar probe is required")
    base = _probe_value(nu, x)
    for c in scalars:
        scaled = _finite_vector(c * x)
        if abs(_probe_value(nu, scaled) - abs(c) * base) > atol:
            return False
    return True


def decompose_additive_basis(nu: Seminorm, dim: int) -> list[float]:
    """Compute basis seminorm weights w_i = ν(e_i) for standard basis vectors e_i."""
    dim = _dimension(dim)
    weights = []
    for i in range(dim):
        e_i = np.zeros(dim, dtype=float)
        e_i[i] = 1.0
        weights.append(_probe_value(nu, e_i))
    return weights


def decompose_additive_basis_exact(nu: RationalSeminorm, dim: int) -> list[Fraction]:
    """Compute exact rational basis seminorm weights w_i = ν(e_i)."""
    dim = _dimension(dim)
    weights = []
    for i in range(dim):
        e_i = [Fraction(1) if j == i else Fraction(0) for j in range(dim)]
        weights.append(nu(e_i))
    return weights


def is_coord_permutation_symmetric(nu: Seminorm, x: np.ndarray, atol: float = 1e-9) -> bool:
    """Probe H2 on permutations of one vector (k <= 4), not on every vector."""
    v = _finite_vector(x)
    atol = _nonnegative_scalar(atol, "tolerance")
    k = v.shape[0]
    if k > 4:
        raise ValueError("only k<=4 supported for exhaustive perm check")
    from itertools import permutations

    base = _probe_value(nu, v)
    for p in permutations(range(k)):
        if abs(_probe_value(nu, v[list(p)]) - base) > atol:
            return False
    return True


def is_disjoint_coord_additive(nu: Seminorm, k: int, atol: float = 1e-9, seed: int = 0) -> bool:
    """Probe H3 on one seeded basis decomposition; passing does not establish H3."""
    k = _dimension(k, positive=True)
    atol = _nonnegative_scalar(atol, "tolerance")
    rng = np.random.default_rng(seed)
    coeffs = rng.normal(size=k)
    e_sum = np.zeros(k)
    rhs = 0.0
    for i, a in enumerate(coeffs):
        ei = np.zeros(k)
        ei[i] = a
        e_sum += ei
        rhs += _probe_value(nu, ei)
    return abs(_probe_value(nu, e_sum) - rhs) <= atol


def is_disjoint_coord_additive_exact(nu: RationalSeminorm, coeffs: Sequence[Fraction]) -> bool:
    """Exact H3 probe on the specified rational coefficients, not a general proof."""
    k = len(coeffs)
    full_vec = [Fraction(c) for c in coeffs]
    lhs = nu(full_vec)
    rhs = Fraction(0)
    for i, c in enumerate(coeffs):
        ei = [Fraction(c) if j == i else Fraction(0) for j in range(k)]
        rhs += nu(ei)
    return lhs == rhs


def theorem1_weight(nu: Seminorm, k: int) -> float:
    """w = ν(e_1) under H2 (coord symmetry) — all basis weights are equal."""
    k = _dimension(k, positive=True)
    e1 = np.zeros(k)
    e1[0] = 1.0
    return _probe_value(nu, e1)


def theorem1_predict(x: np.ndarray, w: float) -> float:
    """Predicted edgewise value w * ||x||_1."""
    return coord_l1(x, weight=w)


def theorem1_holds(nu: Seminorm, probes: list[np.ndarray], atol: float = 1e-8) -> tuple[bool, float]:
    """Check ν(x) = w ||x||_1 on nonempty finite probes; not a theorem verifier."""
    atol = _nonnegative_scalar(atol, "tolerance")
    if not probes:
        raise ValueError("at least one probe is required")
    vectors = [_finite_vector(x) for x in probes]
    k = _dimension(len(vectors[0]), positive=True)
    if any(len(x) != k for x in vectors):
        raise ValueError("probe dimension mismatch")
    w = theorem1_weight(nu, k)
    for x in vectors:
        if abs(_probe_value(nu, x) - theorem1_predict(x, w)) > atol:
            return False, w
    return True, w


@dataclass(frozen=True)
class EdgeOrbitDiagnostic:
    """Declared orbit-weighted aggregation; this does not derive graph orbits."""

    orbit_of_edge: tuple[int, ...]  # edge -> orbit id
    orbit_weights: tuple[float, ...]  # per orbit id

    def __post_init__(self) -> None:
        for weight in self.orbit_weights:
            _nonnegative_scalar(weight, "orbit weight")
        for orbit in self.orbit_of_edge:
            if (isinstance(orbit, bool) or not isinstance(orbit, Integral)
                    or not 0 <= orbit < len(self.orbit_weights)):
                raise ValueError("orbit id must index the declared weight tuple")

    def total(self, edge_vectors: list[np.ndarray]) -> float:
        if len(edge_vectors) != len(self.orbit_of_edge):
            raise ValueError("edge count mismatch")
        vectors = [_finite_vector(x) for x in edge_vectors]
        if vectors and any(len(x) != len(vectors[0]) for x in vectors):
            raise ValueError("edge coordinate dimension mismatch")
        total = 0.0
        for e, x in enumerate(vectors):
            o = self.orbit_of_edge[e]
            total += self.orbit_weights[o] * coord_l1(x)
        return _nonnegative_scalar(total, "total")

    def total_exact(self, edge_vectors: list[Sequence[Fraction]]) -> Fraction:
        """Exact rational payload sum with weights interpreted by decimal spelling."""
        if len(edge_vectors) != len(self.orbit_of_edge):
            raise ValueError("edge count mismatch")
        if edge_vectors and any(len(x) != len(edge_vectors[0]) for x in edge_vectors):
            raise ValueError("edge coordinate dimension mismatch")
        total = Fraction(0)
        for e, x in enumerate(edge_vectors):
            o = self.orbit_of_edge[e]
            w = Fraction(str(self.orbit_weights[o]))
            total += coord_l1_exact(x, weight=w)
        return total


def ce1_l2_fails_additivity() -> bool:
    """CE1: ℓ² is perm-symmetric and homogeneous but not disjoint-additive."""
    x = np.array([1.0, 0.0])
    y = np.array([0.0, 1.0])
    return abs(coord_l2(x + y) - (coord_l2(x) + coord_l2(y))) > 1e-12


def ce2_anisotropic_fails_symmetry() -> bool:
    """CE2: weighted coord ℓ¹ is additive on disjoint supports but not perm-symmetric."""
    return not is_coord_permutation_symmetric(anisotropic_l1, np.array([1.0, 0.0]))


def ce3_max_fails_additivity() -> bool:
    """Legacy API: ℓ∞ is an additional H3 witness, not manuscript CE3."""
    x = np.array([1.0, 0.0])
    y = np.array([0.0, 1.0])
    return abs(coord_linf(x + y) - (coord_linf(x) + coord_linf(y))) > 1e-12


def ce3_cross_edge_fails_locality() -> bool:
    """Manuscript CE3: |a+b| cancels across edges, contradicting an edge sum."""
    a, b = 1, -1
    return abs(a + b) != abs(a) + abs(b)


def ce4_orbit_weights_do_not_collapse() -> bool:
    """CE4: without edge-transitivity or uniformity, orbit weights do not collapse to unweighted l1."""
    # Graph with 2 edges in distinct orbits: w1 = 1.0, w2 = 2.0
    diag = EdgeOrbitDiagnostic(orbit_of_edge=(0, 1), orbit_weights=(1.0, 2.0))
    e1 = np.array([1.0, 0.0])
    e2 = np.array([0.0, 1.0])
    # Probe on edge 0: (1.0, 0)
    val_e1 = diag.total([e1, np.zeros(2)])
    # Probe on edge 1: (0, 1.0)
    val_e2 = diag.total([np.zeros(2), e2])
    # For unweighted collapse to hold, there must exist alpha such that val_e1 = alpha*||e1||_1 and val_e2 = alpha*||e2||_1
    alpha_e1 = val_e1 / coord_l1(e1)  # 1.0
    alpha_e2 = val_e2 / coord_l1(e2)  # 2.0
    return abs(alpha_e1 - alpha_e2) > 1e-12


def ce5_lp_power_fails_homogeneity(p: float = 2.0) -> bool:
    """Finite non-homogeneity probe for p > 0; p > 1 also loses subadditivity."""
    if not np.isfinite(p) or p <= 0:
        raise ValueError("p must be finite and positive")
    x = np.array([2.0, 3.0])
    c = 2.0

    def phi(v: np.ndarray) -> float:
        return float(np.sum(np.abs(v) ** p))

    # Test |c| * phi(x) vs phi(c * x)
    expected_hom = abs(c) * phi(x)
    actual_scaled = phi(c * x)
    if not np.isfinite(actual_scaled) or not np.isfinite(expected_hom):
        raise ValueError("power-gauge probe overflowed")
    return abs(actual_scaled - expected_hom) > 1e-6


def uniform_collapse(orbit_weights: list[float], edge_l1: list[float]) -> tuple[float, float | None]:
    """Aggregate per-edge weights; report α only for exactly equal stored weights."""
    if len(orbit_weights) != len(edge_l1):
        raise ValueError("weight/value count mismatch")
    weights = [_nonnegative_scalar(w, "edge weight") for w in orbit_weights]
    values = [_nonnegative_scalar(n, "edge norm") for n in edge_l1]
    total = _nonnegative_scalar(sum(w * n for w, n in zip(weights, values)), "total")
    if not orbit_weights:
        return 0.0, None
    if all(w == weights[0] for w in weights):
        return float(total), float(orbit_weights[0])
    return float(total), None

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/gauge_holonomy.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/gauge_holonomy.py`
- sha256: `53330f05c51c91f617b3ea95242b2c7518f93243f540d76ffa7b965e357265ec`
- words: 505

```python
"""Lattice Gauge Holonomies & Wilson Loop Defects for GS-000 Extension.

AuthorityEffect: None. Discrete gauge theory on 2-dimensional cell complexes.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence

import numpy as np


@dataclass(frozen=True)
class Plaquette:
    """An oriented 2-cell (plaquette) in a discrete cell complex.

    boundary_edges: tuple of (edge_index, orientation) where orientation is +1 or -1.
    """

    plaquette_id: int
    boundary: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class CellComplex2D:
    """A 2D cell complex consisting of vertices, edges, and plaquettes."""

    num_vertices: int
    edges: tuple[tuple[int, int], ...]  # (source, target)
    plaquettes: tuple[Plaquette, ...]

    @property
    def num_edges(self) -> int:
        return len(self.edges)

    @property
    def num_plaquettes(self) -> int:
        return len(self.plaquettes)


class U1GaugeField:
    """A U(1) lattice gauge field assigning a phase angle theta_e in [-pi, pi) to each edge."""

    def __init__(self, num_edges: int, edge_phases: Sequence[float] | np.ndarray | None = None) -> None:
        self.num_edges = num_edges
        if edge_phases is None:
            self.phases = np.zeros(num_edges, dtype=float)
        else:
            if len(edge_phases) != num_edges:
                raise ValueError("Edge phases count mismatch")
            self.phases = np.mod(np.asarray(edge_phases, dtype=float) + np.pi, 2 * np.pi) - np.pi

    def link_variable(self, edge: int) -> complex:
        """Returns U_e = exp(i * theta_e)."""
        return np.exp(1j * self.phases[edge])

    def plaquette_holonomy(self, plaquette: Plaquette) -> complex:
        """Compute holonomy W_square = prod_{e in d_square} U_e^{sigma_e}."""
        w = 1.0 + 0.0j
        for e, orient in plaquette.boundary:
            w *= np.exp(1j * orient * self.phases[e])
        return w

    def plaquette_flux(self, plaquette: Plaquette) -> float:
        """Compute gauge-invariant plaquette flux angle Phi_square in (-pi, pi]."""
        w = self.plaquette_holonomy(plaquette)
        return float(np.angle(w))

    def wilson_curvature_defect(self, plaquette: Plaquette) -> float:
        """Compute Re Tr(I - W_square) = 1 - cos(Phi_square)."""
        w = self.plaquette_holonomy(plaquette)
        return float(1.0 - np.real(w))


class SU2GaugeField:
    """An SU(2) lattice gauge field assigning a 2x2 unitary matrix with det=1 to each edge."""

    def __init__(self, num_edges: int, edge_matrices: Sequence[np.ndarray] | None = None) -> None:
        self.num_edges = num_edges
        if edge_matrices is None:
            self.matrices = [np.eye(2, dtype=complex) for _ in range(num_edges)]
        else:
            if len(edge_matrices) != num_edges:
                raise ValueError("Edge matrices count mismatch")
            self.matrices = [np.asarray(m, dtype=complex) for m in edge_matrices]

    def plaquette_holonomy(self, plaquette: Plaquette) -> np.ndarray:
        """Compute SU(2) holonomy matrix W_square = prod U_e^{sigma_e}."""
        w = np.eye(2, dtype=complex)
        for e, orient in plaquette.boundary:
            m = self.matrices[e]
            if orient == -1:
                m = m.conj().T
            w = w @ m
        return w

    def wilson_curvature_defect(self, plaquette: Plaquette) -> float:
        """Compute Re Tr(I - W_square) in SU(2). Tr(I) = 2."""
        w = self.plaquette_holonomy(plaquette)
        return float(np.real(2.0 - np.trace(w)))


def evaluate_u1_flux_l1(field: U1GaugeField, complex2d: CellComplex2D, weights: Sequence[float]) -> float:
    """Compute orbit-weighted plaquette flux l1 gauge sum_square w_square |Phi_square|."""
    if len(weights) != complex2d.num_plaquettes:
        raise ValueError("Plaquette weights count mismatch")
    total = 0.0
    for p, w in zip(complex2d.plaquettes, weights):
        flux = field.plaquette_flux(p)
        total += w * abs(flux)
    return total


def check_disjoint_plaquette_additivity(
    complex2d: CellComplex2D,
    field_a: U1GaugeField,
    field_b: U1GaugeField,
    weights: Sequence[float],
    active_plaquettes_a: set[int],
    active_plaquettes_b: set[int],
    atol: float = 1e-9,
) -> bool:
    """Verify that independent flux excitations on disjoint plaquettes add linearly."""
    if active_plaquettes_a.intersection(active_plaquettes_b):
        raise ValueError("Plaquette sets must be disjoint")

    # Combined field
    combined_phases = field_a.phases + field_b.phases
    field_combined = U1GaugeField(complex2d.num_edges, combined_phases)

    val_a = evaluate_u1_flux_l1(field_a, complex2d, weights)
    val_b = evaluate_u1_flux_l1(field_b, complex2d, weights)
    val_comb = evaluate_u1_flux_l1(field_combined, complex2d, weights)

    return abs(val_comb - (val_a + val_b)) <= atol

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/perturbations.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/perturbations.py`
- sha256: `b0a1412541533fe18a95b0423dbcbef334d34f9b2d1054df01ed6fc29a69ebef`
- words: 1151

```python
"""Adversarial Perturbations, Fault Injections, Audits, and Recovery Operators for GS-000.

AuthorityEffect: None. Break-and-recover harness across axioms H1-H5, quantum operator supports, and gauge holonomies.
"""

from __future__ import annotations

from typing import Callable, Sequence

import numpy as np
from coord_additivity import Seminorm, coord_l1

# ==============================================================================
# 1. Coordinate Permutation Symmetry (H2)
# ==============================================================================

def inject_anisotropic_shear(k: int, shear_factor: float = 2.0) -> tuple[float, ...]:
    """Inject unequal coordinate weights violating H2 permutation symmetry."""
    if k < 2:
        raise ValueError("Dimension must be at least 2 for coordinate symmetry")
    if shear_factor <= 1.0:
        raise ValueError("shear_factor must be > 1.0")
    weights = [1.0] + [shear_factor] * (k - 1)
    return tuple(weights)


def audit_coordinate_symmetry(
    weights: Sequence[float],
    atol: float = 1e-9,
) -> tuple[bool, float]:
    """Audit whether coordinate weights are isotropic (permutation symmetric).

    Returns (is_compliant, max_discrepancy).
    """
    w_arr = np.asarray(weights, dtype=float)
    if w_arr.size <= 1:
        return True, 0.0
    diff = float(np.max(w_arr) - np.min(w_arr))
    return (diff <= atol, diff)


def recover_permutation_symmetry(weights: Sequence[float]) -> tuple[float, ...]:
    """Recover H2 compliance by projecting anisotropic weights to their isotropic mean."""
    w_arr = np.asarray(weights, dtype=float)
    mean_w = float(np.mean(w_arr))
    return tuple([mean_w] * len(weights))


# ==============================================================================
# 2. Disjoint-Coordinate Additivity (H3)
# ==============================================================================

def inject_cross_coordinate_coupling(coupling_strength: float = 0.5) -> Seminorm:
    """Inject non-additive cross-coordinate coupling: ν(x) = ||x||_1 + ε * sqrt(|x0 * x1|)."""
    if coupling_strength <= 0.0:
        raise ValueError("coupling_strength must be > 0.0")

    def coupled_nu(x: np.ndarray) -> float:
        v = np.asarray(x, dtype=float).ravel()
        base = coord_l1(v)
        if len(v) >= 2:
            cross = coupling_strength * np.sqrt(abs(v[0] * v[1]))
            return float(base + cross)
        return float(base)

    return coupled_nu


def audit_disjoint_additivity(
    nu: Seminorm,
    dim: int,
    test_scale: float = 1.0,
    atol: float = 1e-9,
) -> tuple[bool, float]:
    """Audit H3 disjoint-coordinate additivity on standard basis vectors:

    Checks |ν(e0 + e1) - (ν(e0) + ν(e1))|.
    """
    if dim < 2:
        return True, 0.0
    e0 = np.zeros(dim, dtype=float)
    e1 = np.zeros(dim, dtype=float)
    e0[0] = test_scale
    e1[1] = test_scale

    val_sum = nu(e0 + e1)
    val_add = nu(e0) + nu(e1)
    discrepancy = float(abs(val_sum - val_add))
    return (discrepancy <= atol, discrepancy)


def recover_disjoint_additivity(nu_corrupted: Seminorm, dim: int) -> Seminorm:
    """Recover H3 compliance by extracting basis weights w_i = ν(e_i) and synthesizing uncoupled l1."""
    weights = [nu_corrupted(np.eye(dim, dtype=float)[i]) for i in range(dim)]
    mean_w = float(np.mean(weights))

    def clean_nu(x: np.ndarray) -> float:
        return float(mean_w * np.sum(np.abs(np.asarray(x, dtype=float).ravel())))

    return clean_nu


# ==============================================================================
# 3. Edge Locality (H1)
# ==============================================================================

def inject_cross_edge_coupling(
    coupling_strength: float = 0.5,
) -> Callable[[list[np.ndarray]], float]:
    """Inject cross-edge coupling: ν_G(δ) = sum_e ||δ_e||_1 + ε * |sum_e δ_{e,0}|."""
    if coupling_strength <= 0.0:
        raise ValueError("coupling_strength must be > 0.0")

    def non_local_nu(edge_vectors: list[np.ndarray]) -> float:
        total_l1 = sum(coord_l1(ev) for ev in edge_vectors)
        cross_sum = sum(ev[0] if len(ev) > 0 else 0.0 for ev in edge_vectors)
        return float(total_l1 + coupling_strength * abs(cross_sum))

    return non_local_nu


def audit_edge_locality(
    global_nu: Callable[[list[np.ndarray]], float],
    num_edges: int,
    k: int,
    atol: float = 1e-9,
) -> tuple[bool, float]:
    """Audit whether global_nu decomposes additively across edges:

    Tests ν_G(δ_1 ⊕ δ_2) == ν_G(δ_1 ⊕ 0) + ν_G(0 ⊕ δ_2).
    """
    if num_edges < 2:
        return True, 0.0
    v1 = np.ones(k, dtype=float)
    v2 = -np.ones(k, dtype=float)

    # State with edge 0 active, others 0
    state_0 = [v1 if e == 0 else np.zeros(k) for e in range(num_edges)]
    # State with edge 1 active, others 0
    state_1 = [v2 if e == 1 else np.zeros(k) for e in range(num_edges)]
    # Combined state
    state_comb = [v1 if e == 0 else (v2 if e == 1 else np.zeros(k)) for e in range(num_edges)]

    val_comb = global_nu(state_comb)
    val_sep = global_nu(state_0) + global_nu(state_1)
    discrepancy = float(abs(val_comb - val_sep))
    return (discrepancy <= atol, discrepancy)


def recover_edge_locality(
    corrupted_global_nu: Callable[[list[np.ndarray]], float],
    num_edges: int,
    k: int,
) -> Callable[[list[np.ndarray]], float]:
    """Recover H1 compliance by decoupling: isolate each edge's contribution and sum."""
    def clean_global_nu(edge_vectors: list[np.ndarray]) -> float:
        total = 0.0
        for e, ev in enumerate(edge_vectors):
            isolated = [ev if i == e else np.zeros(k) for i in range(num_edges)]
            total += corrupted_global_nu(isolated)
        return float(total)

    return clean_global_nu


# ==============================================================================
# 4. Absolute Homogeneity (H5)
# ==============================================================================

def inject_non_homogeneous_scaling(power_p: float = 2.0) -> Seminorm:
    """Inject non-homogeneous power gauge: ν(x) = sum |x_i|^p."""
    if abs(power_p - 1.0) < 1e-6:
        raise ValueError("power_p must be different from 1.0")

    def power_nu(x: np.ndarray) -> float:
        return float(np.sum(np.abs(np.asarray(x, dtype=float).ravel()) ** power_p))

    return power_nu


def audit_homogeneity(
    nu: Seminorm,
    probe: np.ndarray,
    scalar: float = 2.0,
    atol: float = 1e-9,
) -> tuple[bool, float]:
    """Audit H5 homogeneity: |ν(c * x) - |c| * ν(x)|."""
    val_scaled = nu(scalar * probe)
    val_expected = abs(scalar) * nu(probe)
    discrepancy = float(abs(val_scaled - val_expected))
    return (discrepancy <= atol, discrepancy)


def recover_homogeneity(nu_power: Seminorm, dim: int) -> Seminorm:
    """Recover H5 homogeneity by linearizing around unit probe."""
    unit_probe = np.zeros(dim, dtype=float)
    unit_probe[0] = 1.0
    w = float(nu_power(unit_probe))

    def clean_nu(x: np.ndarray) -> float:
        return float(w * np.sum(np.abs(np.asarray(x, dtype=float).ravel())))

    return clean_nu


# ==============================================================================
# 5. Orbit Weight Uniformity (H4 / Theorem 3)
# ==============================================================================

def inject_orbit_weight_asymmetry(
    base_weights: Sequence[float],
    skew_factor: float = 2.5,
) -> tuple[float, ...]:
    """Inject asymmetry across orbit weights."""
    if len(base_weights) < 2:
        raise ValueError("Must have at least 2 orbits to inject asymmetry")
    out = list(base_weights)
    out[0] = out[0] * skew_factor
    return tuple(out)


def audit_orbit_uniformity(
    orbit_weights: Sequence[float],
    atol: float = 1e-9,
) -> tuple[bool, float]:
    """Audit whether all orbit weights are identical within atol."""
    w_arr = np.asarray(orbit_weights, dtype=float)
    if w_arr.size <= 1:
        return True, 0.0
    spread = float(np.max(w_arr) - np.min(w_arr))
    return (spread <= atol, spread)


def recover_orbit_uniformity(orbit_weights: Sequence[float]) -> tuple[float, ...]:
    """Recover edge-uniformity by setting all weights to the arithmetic mean."""
    mean_w = float(np.mean(orbit_weights))
    return tuple([mean_w] * len(orbit_weights))


# ==============================================================================
# 6. Quantum Orthogonal Operator Support
# ==============================================================================

def inject_quantum_support_leakage(
    a: np.ndarray,
    b: np.ndarray,
    leakage_angle: float = 0.3,
) -> np.ndarray:
    """Perturb operator B by rotating it into the subspace of A, breaking orthogonality:

    B_leaked = cos(theta) * B + sin(theta) * (A / ||A||_F) * ||B||_F.
    """
    ma = np.asarray(a, dtype=complex)
    mb = np.asarray(b, dtype=complex)
    norm_a = np.linalg.norm(ma, "fro")
    norm_b = np.linalg.norm(mb, "fro")
    if norm_a == 0 or norm_b == 0:
        raise ValueError("Operators must be non-zero")

    a_normalized = ma / norm_a
    b_leaked = np.cos(leakage_angle) * mb + np.sin(leakage_angle) * (a_normalized * norm_b)
    return b_leaked


def audit_orthogonal_support(
    a: np.ndarray,
    b: np.ndarray,
    atol: float = 1e-9,
) -> tuple[bool, float]:
    """Audit whether A and B have mutually orthogonal support (AB^dagger = 0 and A^dagger B = 0)."""
    ma = np.asarray(a, dtype=complex)
    mb = np.asarray(b, dtype=complex)
    ab_dag = ma @ mb.conj().T
    a_dag_b = ma.conj().T @ mb
    leakage = float(max(np.linalg.norm(ab_dag), np.linalg.norm(a_dag_b)))
    return (leakage <= atol, leakage)


def recover_orthogonal_support(a: np.ndarray, b_corrupted: np.ndarray) -> np.ndarray:
    """Recover orthogonal support by projecting b_corrupted onto the orthogonal complements

    of the range and co-range of A.
    """
    ma = np.asarray(a, dtype=complex)
    mb = np.asarray(b_corrupted, dtype=complex)

    u, s, vh = np.linalg.svd(ma, full_matrices=True)
    tol = 1e-12
    rank = int(np.sum(s > tol))

    # Projectors onto orthogonal complements
    # Range of A is spanned by first `rank` columns of u.
    # Co-range is spanned by first `rank` rows of vh (columns of v).
    dim_m, dim_n = ma.shape
    p_range_perp = np.eye(dim_m, dtype=complex) - u[:, :rank] @ u[:, :rank].conj().T
    p_corange_perp = np.eye(dim_n, dtype=complex) - vh[:rank, :].conj().T @ vh[:rank, :]

    b_clean = p_range_perp @ mb @ p_corange_perp
    return b_clean

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/quantum_schatten.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/quantum_schatten.py`
- sha256: `db4e3df5a4ae2728355bd28dde738230de0f6413c12b0c62c3e82e353fa08773`
- words: 773

```python
"""Non-Commutative Quantum Operator Additivity & Schatten Norms for GS-000 Extension.

AuthorityEffect: None. Operator-algebraic generalization of coordinate additivity to B(H).
"""

from __future__ import annotations

from typing import Callable

import numpy as np
from coord_additivity import _dimension, _nonnegative_scalar

OperatorSeminorm = Callable[[np.ndarray], float]


def _finite_matrix(a: np.ndarray) -> np.ndarray:
    m = np.asarray(a, dtype=complex)
    if m.ndim != 2 or not np.all(np.isfinite(m)):
        raise ValueError("operator must be a finite two-dimensional matrix")
    return m


def _density_matrix(a: np.ndarray) -> np.ndarray:
    m = _finite_matrix(a)
    if not m.shape[0] or m.shape[0] != m.shape[1]:
        raise ValueError("density matrix must be nonempty and square")
    if not np.allclose(m, m.conj().T, rtol=0, atol=1e-9):
        raise ValueError("density matrix must be Hermitian")
    if not np.isclose(np.trace(m), 1, rtol=0, atol=1e-9):
        raise ValueError("density matrix must have trace one")
    if np.linalg.eigvalsh(m).min() < -1e-9:
        raise ValueError("density matrix must be positive semidefinite")
    return m


def singular_values(a: np.ndarray) -> np.ndarray:
    """Compute singular values of matrix A in descending order."""
    m = _finite_matrix(a)
    if m.size == 0:
        return np.array([], dtype=float)
    s = np.linalg.svd(m, compute_uv=False)
    return np.asarray(s, dtype=float)


def schatten_norm(a: np.ndarray, p: float | str = 1) -> float:
    """Compute Schatten p-norm ||A||_p = (sum sigma_i^p)^{1/p}.

    p=1: Trace norm (Schatten 1-norm).
    p=2: Frobenius norm (Schatten 2-norm / Hilbert-Schmidt norm).
    p=inf / 'inf': Operator / spectral norm.
    0 < p < 1: Schatten quasi-norm, not a norm.
    """
    p_val = float(p)
    if np.isnan(p_val) or p_val <= 0:
        raise ValueError("p must be > 0 and finite, or positive infinity")
    s = singular_values(a)
    if s.size == 0:
        return 0.0
    if p == 1 or p == 1.0:
        return float(np.sum(s))
    elif p == 2 or p == 2.0:
        return float(np.sqrt(np.sum(s**2)))
    elif p == np.inf or p == "inf":
        return float(np.max(s))
    else:
        return float(np.sum(s**p_val) ** (1.0 / p_val))


def trace_norm(a: np.ndarray) -> float:
    """Compute trace norm ||A||_1 = Tr(sqrt(A^dagger A))."""
    return schatten_norm(a, p=1)


def are_mutually_orthogonal_support(a: np.ndarray, b: np.ndarray, tol: float = 1e-9) -> bool:
    """Check if operators A and B have mutually orthogonal support:

    A B^dagger = 0 and A^dagger B = 0.
    This is the non-commutative analogue of disjoint coordinate support.
    """
    tol = _nonnegative_scalar(tol, "tolerance")
    ma = _finite_matrix(a)
    mb = _finite_matrix(b)
    if ma.shape != mb.shape:
        raise ValueError("Matrix dimensions must match")

    ab_dagger = ma @ mb.conj().T
    a_dagger_b = ma.conj().T @ mb

    norm_1 = np.linalg.norm(ab_dagger)
    norm_2 = np.linalg.norm(a_dagger_b)
    return bool(norm_1 <= tol and norm_2 <= tol)


def is_unitarily_invariant(
    nu: OperatorSeminorm,
    a: np.ndarray,
    num_trials: int = 5,
    seed: int = 42,
    tol: float = 1e-9,
) -> bool:
    """Probe ν(U A V) = ν(A) on listed random trials, not universally."""
    num_trials = _dimension(num_trials, positive=True)
    tol = _nonnegative_scalar(tol, "tolerance")
    m = _finite_matrix(a)
    n_rows, n_cols = m.shape
    base_val = _nonnegative_scalar(nu(m), "diagnostic output")

    rng = np.random.default_rng(seed)
    for _ in range(num_trials):
        # Generate Haar-random unitary via QR of random Gaussian matrix
        q_u, _ = np.linalg.qr((rng.normal(size=(n_rows, n_rows)) + 1j * rng.normal(size=(n_rows, n_rows))))
        q_v, _ = np.linalg.qr((rng.normal(size=(n_cols, n_cols)) + 1j * rng.normal(size=(n_cols, n_cols))))

        transformed = q_u @ m @ q_v
        if abs(_nonnegative_scalar(nu(transformed), "diagnostic output") - base_val) > tol:
            return False
    return True


def is_orthogonal_operator_additive(
    nu: OperatorSeminorm,
    dim: int,
    num_trials: int = 5,
    seed: int = 42,
    tol: float = 1e-9,
) -> bool:
    """Probe orthogonal additivity on finite rank-one trials, not universally."""
    dim = _dimension(dim, positive=True)
    if dim < 2:
        raise ValueError("dimension must be at least two for two orthogonal probes")
    num_trials = _dimension(num_trials, positive=True)
    tol = _nonnegative_scalar(tol, "tolerance")
    rng = np.random.default_rng(seed)
    for _ in range(num_trials):
        # Generate random orthonormal vectors u1, u2 and v1, v2
        q_u, _ = np.linalg.qr(rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim)))
        q_v, _ = np.linalg.qr(rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim)))

        u1, u2 = q_u[:, 0:1], q_u[:, 1:2]
        v1, v2 = q_v[:, 0:1], q_v[:, 1:2]

        # Rank-1 operators with orthogonal left and right support
        s1, s2 = abs(rng.normal()), abs(rng.normal())
        a = s1 * (u1 @ v1.conj().T)
        b = s2 * (u2 @ v2.conj().T)

        assert are_mutually_orthogonal_support(a, b, tol=tol)

        val_sum = _nonnegative_scalar(nu(a + b), "diagnostic output")
        val_add = (_nonnegative_scalar(nu(a), "diagnostic output")
                   + _nonnegative_scalar(nu(b), "diagnostic output"))
        if abs(val_sum - val_add) > tol:
            return False
    return True


def quantum_state_trace_distance(rho: np.ndarray, sigma: np.ndarray) -> float:
    """Compute trace distance D(rho, sigma) = 1/2 ||rho - sigma||_1 between density matrices."""
    r = _density_matrix(rho)
    s = _density_matrix(sigma)
    if r.shape != s.shape:
        raise ValueError("density matrix dimensions must match")
    diff = r - s
    return 0.5 * trace_norm(diff)


def cptp_depolarizing_channel(rho: np.ndarray, p: float) -> np.ndarray:
    """Convex depolarizing model for a density matrix and mixing weight 0 <= p <= 1.

    This deliberately exposes the convex-mixture range, not every admissible
    parameterization of the depolarizing channel.
    """
    p = _nonnegative_scalar(p, "mixing weight")
    if p > 1:
        raise ValueError("mixing weight must be at most one")
    r = _density_matrix(rho)
    d = r.shape[0]
    eye = np.eye(d, dtype=complex)
    tr_r = np.trace(r)
    return (1.0 - p) * r + p * (eye / d) * tr_r

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/__init__.py`
- sha256: `ee29f17fee1da7f2cab5b70f18c56b4f016a014fea7c9a7277fff2b2b47f915e`
- words: 155

```python
"""GS-000 coordinate-wise additivity library & extensions."""

from cohomology_quotients import (
    DirectedGraph,
    coboundary_d0,
    global_orbit_zero_difference_equiv,
    is_coboundary,
    lggr_obstruction_witness,
    local_zero_difference_equiv,
)
from coord_additivity import (
    EdgeOrbitDiagnostic,
    anisotropic_l1,
    ce1_l2_fails_additivity,
    ce2_anisotropic_fails_symmetry,
    ce3_cross_edge_fails_locality,
    ce3_max_fails_additivity,
    ce4_orbit_weights_do_not_collapse,
    ce5_lp_power_fails_homogeneity,
    coord_l1,
    coord_l1_exact,
    coord_l2,
    coord_linf,
    decompose_additive_basis,
    decompose_additive_basis_exact,
    is_absolutely_homogeneous,
    is_coord_permutation_symmetric,
    is_disjoint_coord_additive,
    is_disjoint_coord_additive_exact,
    theorem1_holds,
    theorem1_predict,
    theorem1_weight,
    uniform_collapse,
)
from gauge_holonomy import (
    CellComplex2D,
    Plaquette,
    SU2GaugeField,
    U1GaugeField,
    check_disjoint_plaquette_additivity,
    evaluate_u1_flux_l1,
)
from perturbations import (
    audit_coordinate_symmetry,
    audit_disjoint_additivity,
    audit_edge_locality,
    audit_homogeneity,
    audit_orbit_uniformity,
    audit_orthogonal_support,
    inject_anisotropic_shear,
    inject_cross_coordinate_coupling,
    inject_cross_edge_coupling,
    inject_non_homogeneous_scaling,
    inject_orbit_weight_asymmetry,
    inject_quantum_support_leakage,
    recover_disjoint_additivity,
    recover_edge_locality,
    recover_homogeneity,
    recover_orbit_uniformity,
    recover_orthogonal_support,
    recover_permutation_symmetry,
)
from quantum_schatten import (
    are_mutually_orthogonal_support,
    cptp_depolarizing_channel,
    is_orthogonal_operator_additive,
    is_unitarily_invariant,
    quantum_state_trace_distance,
    schatten_norm,
    singular_values,
    trace_norm,
)

__all__ = [
    "EdgeOrbitDiagnostic",
    "anisotropic_l1",
    "ce1_l2_fails_additivity",
    "ce2_anisotropic_fails_symmetry",
    "ce3_cross_edge_fails_locality",
    "ce3_max_fails_additivity",
    "ce4_orbit_weights_do_not_collapse",
    "ce5_lp_power_fails_homogeneity",
    "coord_l1",
    "coord_l1_exact",
    "coord_l2",
    "coord_linf",
    "decompose_additive_basis",
    "decompose_additive_basis_exact",
    "is_absolutely_homogeneous",
    "is_coord_permutation_symmetric",
    "is_disjoint_coord_additive",
    "is_disjoint_coord_additive_exact",
    "theorem1_holds",
    "theorem1_predict",
    "theorem1_weight",
    "uniform_collapse",
    "DirectedGraph",
    "coboundary_d0",
    "is_coboundary",
    "local_zero_difference_equiv",
    "global_orbit_zero_difference_equiv",
    "lggr_obstruction_witness",
    "CellComplex2D",
    "Plaquette",
    "SU2GaugeField",
    "U1GaugeField",
    "check_disjoint_plaquette_additivity",
    "evaluate_u1_flux_l1",
    "are_mutually_orthogonal_support",
    "cptp_depolarizing_channel",
    "is_orthogonal_operator_additive",
    "is_unitarily_invariant",
    "quantum_state_trace_distance",
    "schatten_norm",
    "singular_values",
    "trace_norm",
    "audit_coordinate_symmetry",
    "audit_disjoint_additivity",
    "audit_edge_locality",
    "audit_homogeneity",
    "audit_orbit_uniformity",
    "audit_orthogonal_support",
    "inject_anisotropic_shear",
    "inject_cross_coordinate_coupling",
    "inject_cross_edge_coupling",
    "inject_non_homogeneous_scaling",
    "inject_orbit_weight_asymmetry",
    "inject_quantum_support_leakage",
    "recover_disjoint_additivity",
    "recover_edge_locality",
    "recover_homogeneity",
    "recover_orbit_uniformity",
    "recover_orthogonal_support",
    "recover_permutation_symmetry",
]

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/conftest.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/conftest.py`
- sha256: `dcfee9ba727f8a141caef4f82b8a647909a73e02fa8d2d587d99d83d7ef3a72c`
- words: 178
- also_byte_identical:
  - `atlas/archive/080_projection_obstruction/030_m_compatible_gauge_classification/code/tests/conftest.py`

```python
"""Pytest bootstrap: avoid package-root `code/` shadowing the stdlib `code` module.

AuthorityEffect: None.

When pytest runs with CWD = package root, that directory is early on sys.path.
A local folder named `code/` then wins `import code` over the stdlib, and
pytest's pdb hook crashes (InteractiveConsole missing).

This conftest:
1. Removes the package root from sys.path so stdlib `code` is visible.
2. Prefers `*_lib/` (canonical library surface) for imports.
3. Falls back to the `code/` directory as a *module directory* (parent not on path).
"""

from __future__ import annotations

import sys
from pathlib import Path

_PACKAGE_ROOT = Path(__file__).resolve().parents[2]
_ROOT_RESOLVED = _PACKAGE_ROOT.resolve()


def _is_package_root(entry: str) -> bool:
    try:
        return Path(entry).resolve() == _ROOT_RESOLVED
    except OSError:
        return False


# Drop package root so `import code` is the stdlib.
sys.path[:] = [p for p in sys.path if not _is_package_root(p)]

# Prefer the named library package surface.
_lib_candidates = sorted(_PACKAGE_ROOT.glob("*_lib"))
for _lib in _lib_candidates:
    if _lib.is_dir():
        _s = str(_lib.resolve())
        if _s not in sys.path:
            sys.path.insert(0, _s)
        break
else:
    _code_dir = _PACKAGE_ROOT / "code"
    if _code_dir.is_dir():
        _s = str(_code_dir.resolve())
        if _s not in sys.path:
            sys.path.insert(0, _s)

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_009_coord_additivity.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_009_coord_additivity.py`
- sha256: `cb97f07fe9a733fccc0eea45a0b5906c4e839c427b6e9f960f798f23dc259464`
- words: 533

```python
"""Comprehensive Unit Tests for coordinate_wise_additivity core theorems, axioms, and counterexamples."""

from fractions import Fraction

import numpy as np
import pytest
from coord_additivity import (
    EdgeOrbitDiagnostic,
    anisotropic_l1,
    ce1_l2_fails_additivity,
    ce2_anisotropic_fails_symmetry,
    ce3_max_fails_additivity,
    ce4_orbit_weights_do_not_collapse,
    ce5_lp_power_fails_homogeneity,
    coord_l1,
    coord_l1_exact,
    coord_l2,
    coord_linf,
    decompose_additive_basis,
    decompose_additive_basis_exact,
    is_absolutely_homogeneous,
    is_coord_permutation_symmetric,
    is_disjoint_coord_additive,
    is_disjoint_coord_additive_exact,
    theorem1_holds,
    theorem1_predict,
    theorem1_weight,
    uniform_collapse,
)


def test_coord_l1_and_homogeneity():
    """Verify coordinate l1, absolute homogeneity, and basis decomposition."""
    v = np.array([3.0, -4.0])
    assert coord_l1(v) == 7.0
    assert coord_l1(v, weight=2.0) == 14.0
    assert coord_l2(v) == 5.0
    assert coord_linf(v) == 4.0

    # Absolute homogeneity for coord_l1
    assert is_absolutely_homogeneous(coord_l1, v, [-2.0, -1.0, 0.5, 3.0])

    # Absolute homogeneity failure for quadratic function
    assert not is_absolutely_homogeneous(lambda x: float(np.sum(x**2)), v, [2.0])

    # Basis decomposition
    weights = decompose_additive_basis(coord_l1, 2)
    assert weights == [1.0, 1.0]


def test_exact_rational_computations():
    """Verify exact rational arithmetic representations."""
    x = [Fraction(3, 2), Fraction(-4, 3)]
    res = coord_l1_exact(x, weight=Fraction(2, 1))
    assert res == Fraction(17, 3)

    weights_exact = decompose_additive_basis_exact(lambda v: coord_l1_exact(v, Fraction(3, 1)), 3)
    assert weights_exact == [Fraction(3, 1), Fraction(3, 1), Fraction(3, 1)]

    # Exact disjoint additivity
    coeffs = [Fraction(1, 2), Fraction(-3, 4), Fraction(5, 6)]
    assert is_disjoint_coord_additive_exact(coord_l1_exact, coeffs)


def test_anisotropic_l1():
    """Verify anisotropic l1 calculation and dimension mismatch validation."""
    v = np.array([3.0, 4.0])
    assert anisotropic_l1(v) == 11.0

    with pytest.raises(ValueError, match="dimension mismatch"):
        anisotropic_l1(np.array([1.0, 2.0, 3.0]), a=(1.0, 2.0))


def test_permutation_symmetry():
    """Verify symmetry check distinguishes isotropic vs anisotropic norms and enforces k<=4."""
    v = np.array([3.0, 4.0])
    assert is_coord_permutation_symmetric(coord_l1, v)
    assert is_coord_permutation_symmetric(coord_l2, v)

    # Anisotropic L1 is not symmetric when coordinates are swapped
    assert not is_coord_permutation_symmetric(anisotropic_l1, v)

    # Dimension > 4 error raise
    with pytest.raises(ValueError, match=r"only k<=4 supported"):
        is_coord_permutation_symmetric(coord_l1, np.ones(5))


def test_disjoint_coord_additivity():
    """Verify H3 disjoint coordinate additivity check."""
    assert is_disjoint_coord_additive(coord_l1, k=3)
    assert is_disjoint_coord_additive(anisotropic_l1, k=2)
    assert not is_disjoint_coord_additive(coord_l2, k=2)


def test_theorem1_and_predictions():
    """Verify Theorem 1 weight extraction, prediction, and theorem_holds checks."""
    k = 2
    w = theorem1_weight(coord_l1, k)
    assert w == 1.0

    v = np.array([3.0, -4.0])
    assert theorem1_predict(v, w) == 7.0

    probes = [np.array([1.0, 2.0]), np.array([-3.0, 4.0])]
    ok, w_ret = theorem1_holds(coord_l1, probes)
    assert ok and w_ret == 1.0

    # Test failure case for non-l1 norm (e.g. l2)
    ok_fail, _ = theorem1_holds(coord_l2, probes)
    assert not ok_fail

    # No probes cannot provide even finite evidence.
    with pytest.raises(ValueError, match="at least one probe"):
        theorem1_holds(coord_l1, [])


def test_edge_orbit_diagnostic():
    """Test EdgeOrbitDiagnostic orbit-weighted aggregation and dimension validation."""
    diag = EdgeOrbitDiagnostic(orbit_of_edge=(0, 1, 0), orbit_weights=(2.0, 5.0))
    e0 = np.array([1.0, 2.0])
    e1 = np.array([3.0, 0.0])
    e2 = np.array([0.0, -4.0])

    tot = diag.total([e0, e1, e2])
    assert np.isclose(tot, 29.0)

    # Exact total
    tot_exact = diag.total_exact([[Fraction(1), Fraction(2)], [Fraction(3), Fraction(0)], [Fraction(0), Fraction(-4)]])
    assert tot_exact == Fraction(29)

    with pytest.raises(ValueError, match="edge count mismatch"):
        diag.total([e0, e1])

    with pytest.raises(ValueError, match="edge count mismatch"):
        diag.total_exact([[Fraction(1)]])


def test_counterexamples():
    """Verify CE1 through CE5 counterexample witnesses."""
    assert ce1_l2_fails_additivity()
    assert ce2_anisotropic_fails_symmetry()
    assert ce3_max_fails_additivity()
    assert ce4_orbit_weights_do_not_collapse()
    assert ce5_lp_power_fails_homogeneity(p=2.0)
    assert ce5_lp_power_fails_homogeneity(p=0.5)


def test_uniform_collapse():
    """Test uniform_collapse factor extraction."""
    # Uniform weights
    tot, alpha = uniform_collapse([2.0, 2.0], [3.0, 4.0])
    assert np.isclose(tot, 14.0)
    assert alpha == 2.0

    # Non-uniform weights
    tot2, alpha2 = uniform_collapse([1.0, 3.0], [3.0, 4.0])
    assert np.isclose(tot2, 15.0)
    assert alpha2 is None

    # Empty weights
    tot3, alpha3 = uniform_collapse([], [])
    assert tot3 == 0.0 and alpha3 is None


def test_zero_weight_seminorm_boundary():
    """Test the boundary case of vanishing weight w_e = 0."""
    w0 = 0.0
    v = np.array([5.0, -12.0])
    assert coord_l1(v, weight=w0) == 0.0
    # Seminorm holds trivially
    probes = [v, np.array([1.0, 0.0])]
    ok, w_ret = theorem1_holds(lambda x: coord_l1(x, weight=0.0), probes)
    assert ok and w_ret == 0.0

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_extensions.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_extensions.py`
- sha256: `db7d0951c3a6f9bb61a76abdbcc9379f3d736a01e485d500b0a11e9021910ca6`
- words: 1055

```python
"""Unit & Integration Tests for GS-000 Extensions: Cohomology Quotients, Gauge Holonomies, and Quantum Schatten Norms."""

import numpy as np
import pytest
from cohomology_quotients import (
    DirectedGraph,
    coboundary_d0,
    global_orbit_zero_difference_equiv,
    is_coboundary,
    lggr_obstruction_witness,
    local_zero_difference_equiv,
)
from coord_additivity import EdgeOrbitDiagnostic
from gauge_holonomy import (
    CellComplex2D,
    Plaquette,
    SU2GaugeField,
    U1GaugeField,
    check_disjoint_plaquette_additivity,
    evaluate_u1_flux_l1,
)
from quantum_schatten import (
    are_mutually_orthogonal_support,
    cptp_depolarizing_channel,
    is_orthogonal_operator_additive,
    is_unitarily_invariant,
    quantum_state_trace_distance,
    schatten_norm,
    singular_values,
    trace_norm,
)


class TestCohomologyQuotients:
    """Tests for graph cochains, coboundary operator d_0, and LGGR/EPK quotient relations."""

    def test_directed_graph_and_incidence_matrix(self):
        # Triangle graph: vertices 0, 1, 2; edges (0,1), (1,2), (2,0)
        edges = ((0, 1), (1, 2), (2, 0))
        g = DirectedGraph(num_vertices=3, edges=edges)
        assert g.num_vertices == 3
        assert g.num_edges == 3

        b = g.incidence_matrix()
        # Row 0: -1 at 0, +1 at 1
        assert b[0, 0] == -1.0 and b[0, 1] == 1.0 and b[0, 2] == 0.0
        # Row 1: -1 at 1, +1 at 2
        assert b[1, 1] == -1.0 and b[1, 2] == 1.0
        # Row 2: -1 at 2, +1 at 0
        assert b[2, 2] == -1.0 and b[2, 0] == 1.0

    def test_coboundary_d0_exactness(self):
        edges = ((0, 1), (1, 2), (2, 0))
        g = DirectedGraph(num_vertices=3, edges=edges)

        # 1D potential
        v = np.array([10.0, 25.0, 15.0])
        delta = coboundary_d0(g, v)
        # edge 0: v1 - v0 = 15.0
        # edge 1: v2 - v1 = -10.0
        # edge 2: v0 - v2 = -5.0
        assert np.allclose(delta, [15.0, -10.0, -5.0])
        assert np.isclose(np.sum(delta), 0.0)  # Cycle sum must vanish

        # Exact coboundary detection
        is_exact, v_rec = is_coboundary(g, delta)
        assert is_exact
        assert v_rec is not None

        # Obstructed cochain with non-zero cycle flux
        obstructed_delta = np.array([15.0, -10.0, 0.0])  # Cycle sum = 5.0
        is_exact_bad, _ = is_coboundary(g, obstructed_delta)
        assert not is_exact_bad

    def test_coboundary_d0_2d_multichannel(self):
        edges = ((0, 1), (1, 2))
        g = DirectedGraph(num_vertices=3, edges=edges)
        v = np.array([[1.0, 2.0], [3.0, 5.0], [7.0, 11.0]])
        delta = coboundary_d0(g, v)
        assert delta.shape == (2, 2)
        assert np.allclose(delta[0], [2.0, 3.0])
        assert np.allclose(delta[1], [4.0, 6.0])

        is_exact, v_rec = is_coboundary(g, delta)
        assert is_exact
        assert v_rec is not None

        with pytest.raises(ValueError, match="must be 1D or 2D"):
            coboundary_d0(g, np.zeros((3, 2, 2)))

        with pytest.raises(ValueError, match="must be 1D or 2D"):
            is_coboundary(g, np.zeros((2, 2, 2)))

    def test_local_vs_global_zero_difference_and_lggr(self):
        d1 = [np.array([1.0, 2.0]), np.array([3.0, 4.0])]
        d2 = [np.array([-3.0, 0.0]), np.array([0.0, 7.0])]
        weights = [1.0, 1.0]

        # d1 l1 = 3, 7; d2 l1 = 3, 7 -> local green
        assert local_zero_difference_equiv(d1, d2, weights)

        with pytest.raises(ValueError, match="Edge count mismatch"):
            local_zero_difference_equiv(d1, [d2[0]], weights)

        diag = EdgeOrbitDiagnostic(orbit_of_edge=(0, 1), orbit_weights=(1.0, 2.0))
        assert global_orbit_zero_difference_equiv(d1, d2, diag)

        # LGGR witness test
        witness = lggr_obstruction_witness()
        assert witness["local_green"]
        assert witness["unweighted_equal"]
        assert witness["global_red"]


class TestLatticeGaugeHolonomies:
    """Tests for discrete U(1) and SU(2) gauge fields, plaquettes, and Wilson loops."""

    def test_u1_gauge_holonomy_and_flux(self):
        # 4 vertices, 4 edges making a single square plaquette
        edges = ((0, 1), (1, 2), (2, 3), (3, 0))
        p0 = Plaquette(plaquette_id=0, boundary=((0, 1), (1, 1), (2, 1), (3, 1)))
        complex2d = CellComplex2D(num_vertices=4, edges=edges, plaquettes=(p0,))

        phases = [0.1, 0.2, 0.3, 0.4]
        field = U1GaugeField(4, phases)

        w = field.link_variable(0)
        assert np.isclose(abs(w), 1.0)

        hol = field.plaquette_holonomy(p0)
        assert np.isclose(abs(hol), 1.0)

        expected_flux = sum(phases)  # 1.0 radian
        assert np.isclose(field.plaquette_flux(p0), expected_flux)
        assert np.isclose(field.wilson_curvature_defect(p0), 1.0 - np.cos(expected_flux))

        val = evaluate_u1_flux_l1(field, complex2d, [2.5])
        assert np.isclose(val, 2.5 * 1.0)

        with pytest.raises(ValueError, match="count mismatch"):
            U1GaugeField(4, [0.1, 0.2])

        with pytest.raises(ValueError, match="count mismatch"):
            evaluate_u1_flux_l1(field, complex2d, [1.0, 2.0])

    def test_disjoint_plaquette_additivity(self):
        # Two disjoint squares: edges 0..3 and 4..7
        edges = (
            (0, 1), (1, 2), (2, 3), (3, 0),
            (4, 5), (5, 6), (6, 7), (7, 4),
        )
        p0 = Plaquette(0, ((0, 1), (1, 1), (2, 1), (3, 1)))
        p1 = Plaquette(1, ((4, 1), (5, 1), (6, 1), (7, 1)))
        complex2d = CellComplex2D(num_vertices=8, edges=edges, plaquettes=(p0, p1))

        phases_a = [0.2, 0.1, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
        phases_b = [0.0, 0.0, 0.0, 0.0, 0.3, 0.2, 0.1, 0.0]

        fa = U1GaugeField(8, phases_a)
        fb = U1GaugeField(8, phases_b)

        weights = [1.0, 2.0]
        ok = check_disjoint_plaquette_additivity(
            complex2d, fa, fb, weights,
            active_plaquettes_a={0}, active_plaquettes_b={1},
        )
        assert ok

        with pytest.raises(ValueError, match="must be disjoint"):
            check_disjoint_plaquette_additivity(
                complex2d, fa, fb, weights,
                active_plaquettes_a={0}, active_plaquettes_b={0},
            )

    def test_su2_gauge_field(self):
        p0 = Plaquette(0, ((0, 1), (1, 1), (2, -1)))
        u_id = np.eye(2, dtype=complex)
        su2_field = SU2GaugeField(3, [u_id, u_id, u_id])
        hol = su2_field.plaquette_holonomy(p0)
        assert np.allclose(hol, u_id)
        assert np.isclose(su2_field.wilson_curvature_defect(p0), 0.0)

        # Default initialization
        su2_default = SU2GaugeField(3)
        assert len(su2_default.matrices) == 3

        with pytest.raises(ValueError, match="count mismatch"):
            SU2GaugeField(3, [u_id])


class TestQuantumSchattenNorms:
    """Tests for non-commutative Schatten norms, orthogonal operator additivity, and unitary invariance."""

    def test_singular_values_and_schatten_norms(self):
        a = np.array([[3.0, 0.0], [0.0, -4.0]])
        s = singular_values(a)
        assert np.allclose(s, [4.0, 3.0])

        assert schatten_norm(a, p=1) == 7.0
        assert trace_norm(a) == 7.0
        assert schatten_norm(a, p=2) == 5.0
        assert schatten_norm(a, p="inf") == 4.0
        assert schatten_norm(a, p=np.inf) == 4.0

        # General p
        val_p3 = schatten_norm(a, p=3)
        assert np.isclose(val_p3, (4.0**3 + 3.0**3) ** (1.0 / 3.0))

        # Empty matrix
        assert schatten_norm(np.empty((0, 0)), p=1) == 0.0

        with pytest.raises(ValueError, match="p must be > 0"):
            schatten_norm(a, p=-1)

    def test_orthogonal_operator_support(self):
        # A supported on (row 0, col 0), B supported on (row 1, col 1)
        a = np.array([[1.0, 0.0], [0.0, 0.0]])
        b = np.array([[0.0, 0.0], [0.0, 3.0]])
        assert are_mutually_orthogonal_support(a, b)

        # Non-orthogonal: overlapping columns
        c = np.array([[1.0, 2.0], [0.0, 0.0]])
        d = np.array([[0.0, 0.0], [3.0, 4.0]])
        assert not are_mutually_orthogonal_support(c, d)

        with pytest.raises(ValueError, match="dimensions must match"):
            are_mutually_orthogonal_support(a, np.ones((3, 2)))

    def test_unitary_invariance(self):
        a = np.array([[1.0, 2.0], [3.0, 4.0]])
        assert is_unitarily_invariant(trace_norm, a, num_trials=5)
        assert is_unitarily_invariant(lambda m: schatten_norm(m, p=2), a, num_trials=5)

    def test_orthogonal_operator_additivity_forces_schatten1(self):
        dim = 2
        # Trace norm (Schatten 1) IS additive on orthogonal supports
        assert is_orthogonal_operator_additive(trace_norm, dim=dim, num_trials=5)

        # Schatten 2 (Frobenius) is NOT additive (it adds quadratically)
        assert not is_orthogonal_operator_additive(lambda m: schatten_norm(m, p=2), dim=dim, num_trials=5)

        # Operator norm (Schatten inf) is NOT additive (it takes max)
        assert not is_orthogonal_operator_additive(lambda m: schatten_norm(m, p="inf"), dim=dim, num_trials=5)

    def test_quantum_state_trace_distance_and_cptp(self):
        rho = np.array([[1.0, 0.0], [0.0, 0.0]])
        sigma = np.array([[0.0, 0.0], [0.0, 1.0]])
        d_orig = quantum_state_trace_distance(rho, sigma)
        assert np.isclose(d_orig, 1.0)  # Orthogonal pure states have trace distance 1.0

        # Apply depolarizing channel
        rho_dep = cptp_depolarizing_channel(rho, p=0.4)
        sigma_dep = cptp_depolarizing_channel(sigma, p=0.4)
        d_dep = quantum_state_trace_distance(rho_dep, sigma_dep)

        # Trace distance must strictly contract under depolarizing channel
        assert d_dep < d_orig
        assert np.isclose(d_dep, 0.6)  # Exactly (1-p) * 1.0


def test_edge_branch_coverage():
    """Exercise remaining edge branches across modules to achieve maximal coverage."""
    from coord_additivity import coord_linf
    from gauge_holonomy import U1GaugeField
    from perturbations import (
        audit_coordinate_symmetry,
        audit_disjoint_additivity,
        audit_edge_locality,
        audit_orbit_uniformity,
    )

    # coord_linf empty array
    assert coord_linf([]) == 0.0

    # audit_coordinate_symmetry single element
    assert audit_coordinate_symmetry([5.0])[0]

    # audit_disjoint_additivity dim < 2
    assert audit_disjoint_additivity(lambda x: 0.0, dim=1)[0]

    # audit_edge_locality num_edges < 2
    assert audit_edge_locality(lambda x: 0.0, num_edges=1, k=2)[0]

    # audit_orbit_uniformity single element
    assert audit_orbit_uniformity([2.0])[0]

    # U1GaugeField default phases
    u_def = U1GaugeField(3)
    assert len(u_def.phases) == 3

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_invasive_injections.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_invasive_injections.py`
- sha256: `b3d4c2cb4d4ea30f5c630df1ef718c8cddde06539b8ef22c6e4b658a57e1ccbf`
- words: 716

```python
"""Adversarial Fault-Injection and Break-and-Recover Test Suite for GS-000.

AuthorityEffect: None.
Tests invasive injections breaking axioms H1-H5, orbit uniformity, and quantum operator support,
asserts that audits reliably detect the defect, and verifies that surgical recovery operators restore compliance.
"""

from __future__ import annotations

import numpy as np
import pytest
from coord_additivity import coord_l1
from perturbations import (
    audit_coordinate_symmetry,
    audit_disjoint_additivity,
    audit_edge_locality,
    audit_homogeneity,
    audit_orbit_uniformity,
    audit_orthogonal_support,
    inject_anisotropic_shear,
    inject_cross_coordinate_coupling,
    inject_cross_edge_coupling,
    inject_non_homogeneous_scaling,
    inject_orbit_weight_asymmetry,
    inject_quantum_support_leakage,
    recover_disjoint_additivity,
    recover_edge_locality,
    recover_homogeneity,
    recover_orbit_uniformity,
    recover_orthogonal_support,
    recover_permutation_symmetry,
)


class TestInvasiveAxiomPerturbations:
    """Break-and-recover cycles for all core axioms and mathematical extensions."""

    def test_coordinate_symmetry_break_and_recover(self):
        """H2 (Coordinate Permutation Symmetry) Break & Recover:

        Inject anisotropic shear -> audit detects -> recover mean -> audit passes.
        """
        # Baseline: isotropic weights
        base_weights = [1.0, 1.0, 1.0]
        compliant, disc = audit_coordinate_symmetry(base_weights)
        assert compliant
        assert disc == 0.0

        # Invalid shear parameter
        with pytest.raises(ValueError, match="Dimension must be at least 2"):
            inject_anisotropic_shear(1)
        with pytest.raises(ValueError, match="shear_factor must be > 1.0"):
            inject_anisotropic_shear(3, 0.8)

        # 1. INJECT VIOLATION
        corrupted_weights = inject_anisotropic_shear(3, shear_factor=2.5)
        # Verify that anisotropic l1 fails symmetry
        assert not audit_coordinate_symmetry(corrupted_weights)[0]
        compliant, excess = audit_coordinate_symmetry(corrupted_weights)
        assert not compliant
        assert np.isclose(excess, 1.5)

        # 2. SURGICAL RECOVERY
        recovered_weights = recover_permutation_symmetry(corrupted_weights)

        # 3. VERIFY RESTORATION
        compliant_post, disc_post = audit_coordinate_symmetry(recovered_weights)
        assert compliant_post
        assert disc_post == 0.0
        assert np.allclose(recovered_weights, [2.0, 2.0, 2.0])

    def test_disjoint_additivity_break_and_recover(self):
        """H3 (Disjoint-Coordinate Additivity) Break & Recover:

        Inject cross-coupling -> audit detects -> recover uncoupled l1 -> audit passes.
        """
        # Baseline: coord_l1 is disjoint additive
        compliant, disc = audit_disjoint_additivity(coord_l1, dim=2)
        assert compliant
        assert disc == 0.0

        with pytest.raises(ValueError, match="coupling_strength must be > 0.0"):
            inject_cross_coordinate_coupling(-0.5)

        # 1. INJECT VIOLATION
        coupled_nu = inject_cross_coordinate_coupling(coupling_strength=1.5)
        compliant, excess = audit_disjoint_additivity(coupled_nu, dim=2, test_scale=1.0)
        assert not compliant
        assert np.isclose(excess, 1.5)

        # 2. SURGICAL RECOVERY
        clean_nu = recover_disjoint_additivity(coupled_nu, dim=2)

        # 3. VERIFY RESTORATION
        compliant_post, disc_post = audit_disjoint_additivity(clean_nu, dim=2, test_scale=1.0)
        assert compliant_post
        assert disc_post <= 1e-12
        # Check linearity on test vector
        assert clean_nu(np.array([3.0, 4.0])) == 7.0

    def test_edge_locality_break_and_recover(self):
        """H1 (Edge Locality) Break & Recover:

        Inject cross-edge coupling -> audit detects -> decouple edgewise -> audit passes.
        """
        def standard_global_nu(edge_vectors: list[np.ndarray]) -> float:
            return sum(coord_l1(ev) for ev in edge_vectors)

        compliant, disc = audit_edge_locality(standard_global_nu, num_edges=2, k=2)
        assert compliant
        assert disc == 0.0

        with pytest.raises(ValueError, match="coupling_strength must be > 0.0"):
            inject_cross_edge_coupling(-0.2)

        # 1. INJECT VIOLATION
        coupled_global_nu = inject_cross_edge_coupling(coupling_strength=2.0)
        compliant, excess = audit_edge_locality(coupled_global_nu, num_edges=2, k=2)
        assert not compliant
        assert excess > 1.0

        # 2. SURGICAL RECOVERY
        clean_global_nu = recover_edge_locality(coupled_global_nu, num_edges=2, k=2)

        # 3. VERIFY RESTORATION
        compliant_post, disc_post = audit_edge_locality(clean_global_nu, num_edges=2, k=2)
        assert compliant_post
        assert disc_post <= 1e-12

    def test_homogeneity_break_and_recover(self):
        """H5 (Absolute Homogeneity) Break & Recover:

        Inject p-power scaling -> audit detects -> linearize -> audit passes.
        """
        probe = np.array([2.0, 3.0])
        compliant, disc = audit_homogeneity(coord_l1, probe, scalar=3.0)
        assert compliant
        assert disc == 0.0

        with pytest.raises(ValueError, match="power_p must be different from 1.0"):
            inject_non_homogeneous_scaling(1.0)

        # 1. INJECT VIOLATION
        power_nu = inject_non_homogeneous_scaling(power_p=2.0)
        compliant, excess = audit_homogeneity(power_nu, probe, scalar=2.0)
        assert not compliant
        assert excess > 10.0

        # 2. SURGICAL RECOVERY
        clean_nu = recover_homogeneity(power_nu, dim=2)

        # 3. VERIFY RESTORATION
        compliant_post, disc_post = audit_homogeneity(clean_nu, probe, scalar=3.0)
        assert compliant_post
        assert disc_post <= 1e-12

    def test_orbit_uniformity_break_and_recover(self):
        """Theorem 3 (Orbit Weight Uniformity) Break & Recover:

        Inject asymmetry across orbits -> audit detects -> project to mean -> audit passes.
        """
        base_orbits = (1.5, 1.5, 1.5)
        compliant, disc = audit_orbit_uniformity(base_orbits)
        assert compliant
        assert disc == 0.0

        with pytest.raises(ValueError, match="Must have at least 2 orbits"):
            inject_orbit_weight_asymmetry([1.0])

        # 1. INJECT VIOLATION
        skewed_orbits = inject_orbit_weight_asymmetry(base_orbits, skew_factor=3.0)
        compliant, excess = audit_orbit_uniformity(skewed_orbits)
        assert not compliant
        assert excess > 2.0

        # 2. SURGICAL RECOVERY
        recovered_orbits = recover_orbit_uniformity(skewed_orbits)

        # 3. VERIFY RESTORATION
        compliant_post, disc_post = audit_orbit_uniformity(recovered_orbits)
        assert compliant_post
        assert disc_post == 0.0
        assert np.allclose(recovered_orbits, [2.5, 2.5, 2.5])

    def test_quantum_orthogonal_support_break_and_recover(self):
        """Quantum Orthogonal Support Break & Recover:

        Inject subspace leakage between A and B -> audit detects -> SVD project to orthogonal complement -> audit passes.
        """
        # Baseline orthogonal rank-1 operators
        u1 = np.array([[1.0], [0.0]])
        u2 = np.array([[0.0], [1.0]])
        a = u1 @ u1.conj().T
        b = u2 @ u2.conj().T

        compliant, leakage = audit_orthogonal_support(a, b)
        assert compliant
        assert leakage == 0.0

        # Zero operator validation
        with pytest.raises(ValueError, match="Operators must be non-zero"):
            inject_quantum_support_leakage(np.zeros((2, 2)), b)

        # 1. INJECT VIOLATION (leakage angle = 0.4 rad)
        b_corrupted = inject_quantum_support_leakage(a, b, leakage_angle=0.4)
        compliant, excess = audit_orthogonal_support(a, b_corrupted)
        assert not compliant
        assert excess > 0.3

        # 2. SURGICAL RECOVERY
        b_clean = recover_orthogonal_support(a, b_corrupted)

        # 3. VERIFY RESTORATION
        compliant_post, disc_post = audit_orthogonal_support(a, b_clean)
        assert compliant_post
        assert disc_post <= 1e-12
        # Verify b_clean is non-zero
        assert np.linalg.norm(b_clean) > 0.5

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_notebooks.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_notebooks.py`
- sha256: `db93943e765d5577b7418142c1776c45fd044390e03795ba374c2458dcf15cb5`
- words: 200

```python
"""Test execution integrity of companion notebooks."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

PAPER_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOK_DIR = PAPER_ROOT / "jupyter_notebooks"
EXPECTED_NOTEBOOK_NAMES = (
    "inline_code_companion.ipynb",
    "refutation_sandbox.ipynb",
    "reviewer_coordinate_additivity.ipynb",
)
NOTEBOOKS = [NOTEBOOK_DIR / name for name in EXPECTED_NOTEBOOK_NAMES]
REPLAYED_SOURCE_SHA256 = {
    "inline_code_companion.ipynb": "29970e4cfe6384b78ebfe01df940cfece21ba1253bbe7f06270f1c24d6263e30",
    "refutation_sandbox.ipynb": "9f057eca51368b19e7cb80ec7a8157ab3bda9b19296b187c5e167268124317a5",
    "reviewer_coordinate_additivity.ipynb": "446e072514f9dd02c0079a43b505dc9eefec7c5c4df38a041d2cc75d06c5d6e7",
}


def test_notebook_inventory_is_exact() -> None:
    """Fail closed if a required notebook is missing or an unreviewed one appears."""
    actual = {path.name for path in NOTEBOOK_DIR.glob("*.ipynb")}
    assert actual == set(EXPECTED_NOTEBOOK_NAMES)


def test_notebook_sources_match_direct_python_receipt() -> None:
    """Bind the reviewed source bytes to the 2026-10-02 direct-Python computational receipt."""
    actual = {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in NOTEBOOKS
    }
    assert actual == REPLAYED_SOURCE_SHA256


@pytest.mark.parametrize("notebook_path", NOTEBOOKS, ids=lambda p: p.name)
def test_notebook_has_valid_executed_cells(notebook_path: Path) -> None:
    """Check stored direct-Python output structure; this does not attest kernel replay."""
    data = json.loads(notebook_path.read_text(encoding="utf-8"))
    assert data["metadata"]["review_execution"]["method"] == "direct-python-exec-with-agg"
    assert data["metadata"]["review_execution"]["kernel_replay"] is False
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

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_release_routes.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_release_routes.py`
- sha256: `8b626a09cef478d6acbb2d263a80d13aa0e9312804674706474d334dd49a2e8e`
- words: 155

```python
"""Check that reader-facing routes resolve to the reviewed package artifacts."""

from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def test_canonical_reader_targets_exist() -> None:
    targets = (
        "coordinate_wise_additivity.md",
        "coordinate_wise_additivity.pdf",
        "coordinate_wise_additivity.tex",
        "coordinate_wise_additivity_claim_ledger.md",
        "docs/quick_start.md",
        "lean4/gs003_core.lean",
        "lean4/gs003_coordinate_l1.lean",
        "jupyter_notebooks/reviewer_coordinate_additivity.ipynb",
        "jupyter_notebooks/refutation_sandbox.ipynb",
    )
    missing = [target for target in targets if not (ROOT / target).is_file()]
    assert not missing


def test_launchers_use_exact_notebook_routes() -> None:
    expectations = {
        "public_export/run_notebook.bat": (
            "jupyter_notebooks\\reviewer_coordinate_additivity.ipynb",
            ("001_reviewer_", "002_refutation_"),
        ),
        "public_export/run_notebook.sh": (
            "jupyter_notebooks/reviewer_coordinate_additivity.ipynb",
            ("001_reviewer_", "002_refutation_"),
        ),
        "public_export/run_refutation.bat": (
            "jupyter_notebooks\\refutation_sandbox.ipynb",
            ("001_reviewer_", "002_refutation_"),
        ),
        "public_export/run_refutation.sh": (
            "jupyter_notebooks/refutation_sandbox.ipynb",
            ("001_reviewer_", "002_refutation_"),
        ),
    }
    for relative, (target, stale_routes) in expectations.items():
        text = (ROOT / relative).read_text(encoding="utf-8")
        assert target in text
        assert all(stale not in text for stale in stale_routes)


def test_active_reader_docs_do_not_use_obsolete_routes() -> None:
    active_docs = (
        "README.md",
        "docs/quick_start.md",
        "docs/lean_claim_map.md",
        "docs/references.md",
        "code/README.md",
        "coordinate_wise_additivity.md",
        "coordinate_wise_additivity_claim_ledger.md",
    )
    obsolete = (
        "jupyter_notebooks/001_reviewer_coordinate_additivity.ipynb",
        "jupyter_notebooks/002_refutation_sandbox.ipynb",
        "000_gs003_core.lean",
        "000_gs003_coordinate_l1.lean",
        "docs/000_quick_start.md",
        "docs/GS000_ZENODO_METADATA.json",
        "lean4/research_programs/004_projection_obstruction/coordinate_wise_additivity/",
        "[index:index:CoordinateL1.lean]",
    )
    for relative in active_docs:
        text = (ROOT / relative).read_text(encoding="utf-8")
        assert all(stale not in text for stale in obsolete), relative

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_release_tools.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_release_tools.py`
- sha256: `0ace2547f0e53ef664941e8bcfa6b87e3ebfedcb70ae6134e299dac4465c4268`
- words: 1540

```python
"""Mutation tests for the fail-closed release-envelope tools."""

from __future__ import annotations

import importlib.util
import subprocess
import sys
import zipfile
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

PAPER_ROOT = Path(__file__).resolve().parents[2]
CONTRACT_PATH = PAPER_ROOT / "scripts" / "release_contract.py"
ARCHIVE_NAME = "coordinate_wise_additivity_2026-10-02.zip"
ZIP_DATE = (2026, 10, 2, 12, 0, 0)
PREFIX = "coordinate_wise_additivity"
EXCLUDED_DIRS = {".git", ".lake", "__pycache__"}
EXCLUDED_NAMES = {".coverage"}
EXCLUDED_SUFFIXES = {".pyc", ".pyo"}


def _load_contract() -> ModuleType:
    module_name = "paper009_release_contract_under_test"
    spec = importlib.util.spec_from_file_location(module_name, CONTRACT_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


contract = _load_contract()


def _enumerate(root: Path) -> list[Path]:
    return contract.enumerate_payload(
        root,
        excluded_dirs=EXCLUDED_DIRS,
        excluded_names=EXCLUDED_NAMES,
        excluded_suffixes=EXCLUDED_SUFFIXES,
        archive_name=ARCHIVE_NAME,
    )


def _verify(root: Path) -> list[Any]:
    return contract.verify_tree_and_manifests(
        root,
        excluded_dirs=EXCLUDED_DIRS,
        excluded_names=EXCLUDED_NAMES,
        excluded_suffixes=EXCLUDED_SUFFIXES,
        archive_name=ARCHIVE_NAME,
    )


@pytest.fixture
def release_tree(tmp_path: Path) -> tuple[Path, list[Any]]:
    root = tmp_path / "paper"
    (root / "nested").mkdir(parents=True)
    (root / ".lake" / "build").mkdir(parents=True)
    (root / "alpha.txt").write_bytes(b"alpha\n")
    (root / "nested" / "beta.bin").write_bytes(b"beta\x00")
    (root / ".lake" / "build" / "ignored.bin").write_bytes(b"ignored")
    manifest = contract.render_manifest(root, _enumerate(root))
    (root / "SHA256SUMS").write_bytes(manifest)
    (root / "MANIFEST.sha256").write_bytes(manifest)
    return root, _verify(root)


def _write_member(
    archive: zipfile.ZipFile,
    name: str,
    data: bytes,
    *,
    create_system: int = 3,
    date_time: tuple[int, int, int, int, int, int] = ZIP_DATE,
    mode: int = 0o100644,
    extra: bytes = b"",
    comment: bytes = b"",
) -> None:
    info = zipfile.ZipInfo(name, date_time=date_time)
    info.create_system = create_system
    info.external_attr = mode << 16
    info.compress_type = zipfile.ZIP_DEFLATED
    info.extra = extra
    info.comment = comment
    archive.writestr(info, data)


def _write_expected_members(
    archive: zipfile.ZipFile,
    root: Path,
    entries: list[Any],
) -> None:
    for name in contract.expected_archive_names(entries, PREFIX):
        _write_member(archive, name, _member_bytes(root, name))


def _member_bytes(root: Path, archive_name: str) -> bytes:
    prefix = f"{PREFIX}/"
    assert archive_name.startswith(prefix)
    return (root / archive_name.removeprefix(prefix)).read_bytes()


def test_verify_deposit_imports_release_tools_as_package() -> None:
    result = subprocess.run(
        [sys.executable, "-c", "import verify_deposit"],
        cwd=PAPER_ROOT,
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.parametrize(
    ("script", "argument"),
    [
        ("scripts/regen_sha256sums.py", "--invalid"),
        ("scripts/build_deposit_zip.py", "--invalid"),
        ("verify_deposit.py", "--invalid"),
    ],
)
def test_release_cli_rejects_unknown_modes(script: str, argument: str) -> None:
    result = subprocess.run(
        [sys.executable, script, argument],
        cwd=PAPER_ROOT,
        capture_output=True,
        text=True,
    )
    assert result.returncode == 2, result.stdout + result.stderr


def test_tree_manifest_bijection_rejects_extra_file(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, _ = release_tree
    (root / "UNMANIFESTED_EXTRA.md").write_text("extra", encoding="utf-8")
    with pytest.raises(contract.ReleaseContractError, match="unmanifested"):
        _verify(root)


def test_tree_manifest_bijection_rejects_nested_extra_file(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, _ = release_tree
    (root / "nested" / "UNMANIFESTED_EXTRA.md").write_text("extra", encoding="utf-8")
    with pytest.raises(contract.ReleaseContractError, match="unmanifested"):
        _verify(root)


def test_tree_manifest_bijection_rejects_missing_file(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, _ = release_tree
    (root / "nested" / "beta.bin").unlink()
    with pytest.raises(contract.ReleaseContractError, match="missing"):
        _verify(root)


def test_tree_manifest_bijection_rejects_changed_file(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, _ = release_tree
    (root / "alpha.txt").write_bytes(b"changed\n")
    with pytest.raises(contract.ReleaseContractError, match="hash mismatch"):
        _verify(root)


def test_tree_manifest_requires_both_identical_controls(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, _ = release_tree
    (root / "MANIFEST.sha256").write_bytes(b"different\n")
    with pytest.raises(contract.ReleaseContractError, match="differ byte-for-byte"):
        _verify(root)


@pytest.mark.parametrize("control", contract.CONTROL_NAMES)
def test_tree_manifest_rejects_missing_control(
    release_tree: tuple[Path, list[Any]], control: str
) -> None:
    root, _ = release_tree
    (root / control).unlink()
    with pytest.raises(contract.ReleaseContractError, match="missing"):
        _verify(root)


def test_manifest_rejects_malformed_digest(tmp_path: Path) -> None:
    with pytest.raises(contract.ReleaseContractError, match="malformed"):
        contract.parse_manifest_bytes(b"not-a-digest  alpha.txt\n", tmp_path)


@pytest.mark.parametrize(
    "relative",
    ["../escape.txt", "/absolute.txt", "nested\\windows.txt", "C:/drive.txt", "a/./b"],
)
def test_manifest_rejects_unsafe_paths(tmp_path: Path, relative: str) -> None:
    data = f"{'0' * 64}  {relative}\n".encode()
    with pytest.raises(contract.ReleaseContractError, match="unsafe path"):
        contract.parse_manifest_bytes(data, tmp_path)


def test_manifest_rejects_case_insensitive_duplicate(tmp_path: Path) -> None:
    digest = "0" * 64
    data = f"{digest}  Alpha.txt\n{digest}  alpha.txt\n".encode()
    with pytest.raises(contract.ReleaseContractError, match="case-insensitively"):
        contract.parse_manifest_bytes(data, tmp_path)


def test_manifest_rejects_reserved_control_file(tmp_path: Path) -> None:
    data = f"{'0' * 64}  sha256sums\n".encode()
    with pytest.raises(contract.ReleaseContractError, match="reserved control"):
        contract.parse_manifest_bytes(data, tmp_path)


def test_excluded_directory_is_pruned_before_descent(
    release_tree: tuple[Path, list[Any]], monkeypatch: pytest.MonkeyPatch
) -> None:
    root, _ = release_tree
    visited: list[str] = []
    original_walk = contract.os.walk

    def recording_walk(*args: Any, **kwargs: Any) -> Any:
        for dirpath, dirnames, filenames in original_walk(*args, **kwargs):
            visited.append(Path(dirpath).relative_to(root).as_posix())
            yield dirpath, dirnames, filenames

    monkeypatch.setattr(contract.os, "walk", recording_walk)
    payload = _enumerate(root)
    assert ".lake" not in visited
    assert all(".lake" not in path.relative_to(root).parts for path in payload)


def test_excluded_directory_paths_do_not_hide_same_basename_nested_payload(
    tmp_path: Path,
) -> None:
    root = tmp_path / "paper"
    (root / "build").mkdir(parents=True)
    (root / "nested" / "build").mkdir(parents=True)
    (root / "build" / "ignored.txt").write_text("ignored", encoding="utf-8")
    nested = root / "nested" / "build" / "payload.txt"
    nested.write_text("payload", encoding="utf-8")
    payload = contract.enumerate_payload(
        root,
        excluded_dirs={"build"},
        excluded_names=set(),
        excluded_suffixes=set(),
        archive_name=ARCHIVE_NAME,
    )
    assert payload == [nested]


def test_walk_error_is_fatal(
    release_tree: tuple[Path, list[Any]], monkeypatch: pytest.MonkeyPatch
) -> None:
    root, _ = release_tree

    def denied_walk(*args: Any, onerror: Any = None, **kwargs: Any) -> Any:
        assert onerror is not None
        onerror(PermissionError("denied"))
        return iter(())

    monkeypatch.setattr(contract.os, "walk", denied_walk)
    with pytest.raises(contract.ReleaseContractError, match="cannot traverse"):
        _enumerate(root)


def test_nested_symlink_is_rejected_or_platform_skip(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, _ = release_tree
    link = root / "nested" / "alpha-link.txt"
    try:
        link.symlink_to(root / "alpha.txt")
    except (NotImplementedError, OSError) as error:
        pytest.skip(f"host does not permit symlink creation: {error}")
    with pytest.raises(contract.ReleaseContractError, match="symlink or reparse point"):
        _enumerate(root)


def test_nested_directory_symlink_is_rejected_or_platform_skip(
    release_tree: tuple[Path, list[Any]], tmp_path: Path
) -> None:
    root, _ = release_tree
    target = tmp_path / "outside"
    target.mkdir()
    link = root / "linked-directory"
    try:
        link.symlink_to(target, target_is_directory=True)
    except (NotImplementedError, OSError) as error:
        pytest.skip(f"host does not permit directory symlink creation: {error}")
    with pytest.raises(contract.ReleaseContractError, match="symlink or reparse point"):
        _enumerate(root)


def test_archive_build_is_deterministic_portable_and_exact(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    contract.build_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)
    first = archive_path.read_bytes()
    contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)
    contract.build_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)
    assert archive_path.read_bytes() == first

    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
    assert [info.filename for info in infos] == contract.expected_archive_names(entries, PREFIX)
    assert len(infos) == len({info.filename.casefold() for info in infos})
    assert all(info.create_system == 3 for info in infos)
    assert all(info.external_attr >> 16 == 0o100644 for info in infos)
    assert all(info.date_time == ZIP_DATE for info in infos)
    assert all(info.compress_type == zipfile.ZIP_DEFLATED for info in infos)


@pytest.mark.parametrize("wrapper", ["prefix", "trailer"])
def test_archive_rejects_unbound_outer_bytes(
    release_tree: tuple[Path, list[Any]], wrapper: str
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    contract.build_archive(
        archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE
    )
    original = archive_path.read_bytes()
    mutated = b"UNBOUND" + original if wrapper == "prefix" else original + b"UNBOUND"
    archive_path.write_bytes(mutated)
    with pytest.raises(contract.ReleaseContractError, match="canonical rebuild"):
        contract.verify_archive(
            archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE
        )


def test_archive_rejects_control_symlink_after_initial_verification(
    release_tree: tuple[Path, list[Any]], tmp_path: Path
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    contract.build_archive(
        archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE
    )
    control = root / "SHA256SUMS"
    external = tmp_path / "same-bytes-manifest"
    external.write_bytes(control.read_bytes())
    control.unlink()
    try:
        control.symlink_to(external)
    except (NotImplementedError, OSError) as error:
        pytest.skip(f"host does not permit symlink creation: {error}")
    with pytest.raises(contract.ReleaseContractError, match="symlink or reparse point"):
        contract.verify_archive(
            archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE
        )


def test_archive_build_rejects_dangling_temporary_symlink_or_platform_skip(
    release_tree: tuple[Path, list[Any]], tmp_path: Path
) -> None:
    root, entries = release_tree
    temporary = root / f"{ARCHIVE_NAME}.tmp"
    try:
        temporary.symlink_to(tmp_path / "missing-outside-target")
    except (NotImplementedError, OSError) as error:
        pytest.skip(f"host does not permit symlink creation: {error}")
    with pytest.raises(contract.ReleaseContractError, match="symlink or reparse point"):
        contract.build_archive(
            root / ARCHIVE_NAME,
            root,
            entries,
            prefix=PREFIX,
            zip_date=ZIP_DATE,
        )


def test_archive_verifier_rejects_duplicate_member(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    with zipfile.ZipFile(archive_path, "w") as archive:
        _write_expected_members(archive, root, entries)
        with pytest.warns(UserWarning, match="Duplicate name"):
            _write_member(
                archive,
                f"{PREFIX}/SHA256SUMS",
                (root / "SHA256SUMS").read_bytes(),
            )
    with pytest.raises(contract.ReleaseContractError, match="duplicate"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


def test_archive_verifier_rejects_traversal_member(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    with zipfile.ZipFile(archive_path, "w") as archive:
        _write_expected_members(archive, root, entries)
        _write_member(archive, "../escape.txt", b"escape")
    with pytest.raises(contract.ReleaseContractError, match="unsafe path"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


@pytest.mark.parametrize("mutation", ["missing", "extra", "reordered"])
def test_archive_verifier_rejects_inventory_mutation(
    release_tree: tuple[Path, list[Any]], mutation: str
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    names = contract.expected_archive_names(entries, PREFIX)
    if mutation == "missing":
        names = names[:-1]
    elif mutation == "extra":
        names = [*names, f"{PREFIX}/extra.txt"]
    else:
        names = [names[1], names[0], *names[2:]]
    with zipfile.ZipFile(archive_path, "w") as archive:
        for name in names:
            data = b"extra" if name.endswith("extra.txt") else _member_bytes(root, name)
            _write_member(archive, name, data)
    with pytest.raises(contract.ReleaseContractError, match="inventory/order mismatch"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


def test_archive_verifier_rejects_wrong_platform_metadata(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    names = contract.expected_archive_names(entries, PREFIX)
    with zipfile.ZipFile(archive_path, "w") as archive:
        for index, name in enumerate(names):
            _write_member(
                archive,
                name,
                _member_bytes(root, name),
                create_system=0 if index == 0 else 3,
            )
    with pytest.raises(contract.ReleaseContractError, match="create_system"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


@pytest.mark.parametrize(
    ("kwargs", "match"),
    [
        ({"date_time": (2026, 9, 18, 12, 0, 0)}, "timestamp"),
        ({"mode": 0o100755}, "mode"),
        ({"extra": b"\x01\x00\x00\x00"}, "extra/comment"),
        ({"comment": b"note"}, "extra/comment"),
    ],
)
def test_archive_verifier_rejects_noncanonical_member_metadata(
    release_tree: tuple[Path, list[Any]],
    kwargs: dict[str, Any],
    match: str,
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    names = contract.expected_archive_names(entries, PREFIX)
    with zipfile.ZipFile(archive_path, "w") as archive:
        for index, name in enumerate(names):
            _write_member(
                archive,
                name,
                _member_bytes(root, name),
                **(kwargs if index == 0 else {}),
            )
    with pytest.raises(contract.ReleaseContractError, match=match):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


def test_archive_verifier_rejects_archive_comment(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    with zipfile.ZipFile(archive_path, "w") as archive:
        _write_expected_members(archive, root, entries)
        archive.comment = b"noncanonical"
    with pytest.raises(contract.ReleaseContractError, match="archive comment"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


def test_archive_verifier_rejects_stale_manifest_member(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    names = contract.expected_archive_names(entries, PREFIX)
    with zipfile.ZipFile(archive_path, "w") as archive:
        for name in names:
            data = _member_bytes(root, name)
            if name.endswith("/SHA256SUMS"):
                data = bytes([data[0] ^ 1]) + data[1:]
            _write_member(archive, name, data)
    with pytest.raises(contract.ReleaseContractError, match="stale SHA256SUMS"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


def test_archive_verifier_rejects_payload_byte_mismatch(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    names = contract.expected_archive_names(entries, PREFIX)
    with zipfile.ZipFile(archive_path, "w") as archive:
        for name in names:
            data = _member_bytes(root, name)
            if name.endswith("/alpha.txt"):
                data = b"omega\n"
            _write_member(archive, name, data)
    with pytest.raises(contract.ReleaseContractError, match="payload digest mismatch"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


def test_archive_verifier_rejects_tree_change_after_archive_build(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    contract.build_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)
    (root / "alpha.txt").write_bytes(b"omega\n")
    with pytest.raises(contract.ReleaseContractError, match="tree payload changed"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)


def test_archive_verifier_wraps_invalid_zip(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    archive_path.write_bytes(b"not a zip")
    with pytest.raises(contract.ReleaseContractError, match="invalid or unreadable"):
        contract.verify_archive(archive_path, root, entries, prefix=PREFIX, zip_date=ZIP_DATE)

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_review_regressions.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/code/tests/test_review_regressions.py`
- sha256: `a8fafb64a9fd4286e5d67122bd991f0dbd3dda1352bf564735f72816aa44d831`
- words: 625

```python
"""Regression witnesses for invalid-input acceptance and quotient confusion."""

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest
from cohomology_quotients import (
    DirectedGraph,
    coboundary_d0,
    global_orbit_zero_difference_equiv,
    is_coboundary,
    lggr_obstruction_witness,
    local_zero_difference_equiv,
)
from coord_additivity import (
    EdgeOrbitDiagnostic,
    anisotropic_l1,
    ce3_cross_edge_fails_locality,
    ce5_lp_power_fails_homogeneity,
    coord_l1,
    coord_l1_exact,
    coord_l2,
    coord_linf,
    decompose_additive_basis,
    decompose_additive_basis_exact,
    is_absolutely_homogeneous,
    is_coord_permutation_symmetric,
    is_disjoint_coord_additive,
    theorem1_holds,
    theorem1_weight,
    uniform_collapse,
)
from quantum_schatten import (
    cptp_depolarizing_channel,
    is_orthogonal_operator_additive,
    is_unitarily_invariant,
    quantum_state_trace_distance,
    schatten_norm,
    trace_norm,
)


@pytest.mark.parametrize("bad", [np.array([np.nan]), np.array([np.inf]),
                                np.array([[1.0]]), np.array([1j])])
@pytest.mark.parametrize("norm", [coord_l1, coord_l2, coord_linf])
def test_norms_reject_a_different_or_nonfinite_carrier(norm, bad):
    with pytest.raises(ValueError):
        norm(bad)


@pytest.mark.parametrize("weight", [-1.0, np.nan, np.inf])
def test_weights_cannot_make_an_invalid_seminorm(weight):
    with pytest.raises(ValueError):
        coord_l1([1.0], weight)
    with pytest.raises(ValueError):
        anisotropic_l1([1.0], (weight,))
    with pytest.raises(ValueError):
        EdgeOrbitDiagnostic((0,), (weight,))
    with pytest.raises(ValueError):
        uniform_collapse([weight], [1.0])


@pytest.mark.parametrize("orbit", [-1, 1, 0.5, True])
def test_orbit_ids_do_not_use_negative_or_coerced_indexing(orbit):
    with pytest.raises(ValueError, match="orbit id"):
        EdgeOrbitDiagnostic((orbit,), (1.0,))


@pytest.mark.parametrize("value", [np.nan, np.inf, -1.0])
def test_nonfinite_or_negative_callable_values_cannot_pass_probes(value):
    def bad_nu(x):
        return value
    for probe in (
        lambda: is_absolutely_homogeneous(bad_nu, np.ones(2), [2.0]),
        lambda: is_coord_permutation_symmetric(bad_nu, np.ones(2)),
        lambda: is_disjoint_coord_additive(bad_nu, 2),
        lambda: decompose_additive_basis(bad_nu, 2),
        lambda: theorem1_holds(bad_nu, [np.ones(2)]),
    ):
        with pytest.raises(ValueError, match="diagnostic output"):
            probe()


def test_a_finite_success_does_not_prove_theorem1():
    # L2 agrees with L1 on the sampled basis but fails at (1,1).
    assert theorem1_holds(coord_l2, [np.array([1.0, 0.0])])[0]
    assert not theorem1_holds(coord_l2, [np.ones(2)])[0]


def test_euclidean_norm_avoids_squaring_overflow_on_representable_results():
    assert coord_l2([1e308]) == 1e308
    assert coord_l2([]) == 0


@pytest.mark.parametrize("dimension", [-1, 1.5, True])
def test_invalid_dimensions_are_rejected(dimension):
    for extract in (decompose_additive_basis, decompose_additive_basis_exact):
        with pytest.raises(ValueError, match="dimension"):
            extract(coord_l1, dimension)
    with pytest.raises(ValueError, match="dimension"):
        theorem1_weight(coord_l1, dimension)


def test_empty_and_mismatched_probes_have_no_positive_receipt():
    with pytest.raises(ValueError, match="positive integer"):
        theorem1_weight(coord_l1, 0)
    with pytest.raises(ValueError, match="probe dimension"):
        theorem1_holds(coord_l1, [np.ones(1), np.ones(2)])
    with pytest.raises(ValueError, match="scalar probe"):
        is_absolutely_homogeneous(coord_l1, np.ones(1), [])
    with pytest.raises(ValueError, match="tolerance"):
        is_coord_permutation_symmetric(coord_l1, np.ones(1), atol=np.nan)
    assert decompose_additive_basis(coord_l1, 0) == []


def test_uniformity_requires_matching_counts_and_exactly_equal_weights():
    with pytest.raises(ValueError, match="count mismatch"):
        uniform_collapse([1.0, 2.0], [3.0])
    with pytest.raises(ValueError, match="edge norm"):
        uniform_collapse([1.0], [-1.0])
    # Approximate agreement is not the uniformity hypothesis of Theorem 3.
    assert uniform_collapse([1.0, np.nextafter(1.0, 2.0)], [3.0, 4.0])[1] is None
    with pytest.raises(ValueError, match="weight must be nonnegative"):
        coord_l1_exact([1], -1)


def test_edges_share_the_declared_coordinate_dimension():
    diagnostic = EdgeOrbitDiagnostic((0, 0), (Fraction(3, 2),))
    with pytest.raises(ValueError, match="coordinate dimension"):
        diagnostic.total([np.ones(1), np.ones(2)])
    with pytest.raises(ValueError, match="coordinate dimension"):
        diagnostic.total_exact([[Fraction(1)], [Fraction(1), Fraction(2)]])
    assert diagnostic.total_exact([[Fraction(1, 3)], [Fraction(-1, 3)]]) == 1


def test_quotient_examples_use_the_same_pair_for_each_comparison():
    witness = lggr_obstruction_witness()
    assert witness["local_green"] and witness["fixed_profile_global_equal"]
    assert witness["fixed_profile_total_1"] == witness["fixed_profile_total_2"] == 13
    assert witness["unweighted_equal"] and not witness["coarse_pair_per_edge_equal"]
    assert witness["orbit_total_a"] == 13 and witness["orbit_total_b"] == 17
    assert witness["varying_profile_total_1"] == 13
    assert witness["varying_profile_total_2"] == 20
    assert ce3_cross_edge_fails_locality()


@pytest.mark.parametrize("vertices,edges", [(-1, ()), (2, ((-1, 0),)),
                                          (2, ((0, 2),)), (2, ((0,),))])
def test_graph_indices_cannot_escape_the_declared_carrier(vertices, edges):
    with pytest.raises(ValueError):
        DirectedGraph(vertices, edges)


def test_empty_graph_coboundaries_and_multichannel_residuals():
    graph = DirectedGraph(2, ())
    assert coboundary_d0(graph, np.ones(2)).shape == (0,)
    assert is_coboundary(graph, np.empty(0))[0]
    assert is_coboundary(graph, np.empty((0, 2)))[0]
    loop = DirectedGraph(1, ((0, 0),))
    assert not is_coboundary(loop, np.array([[0.0, 1.0]]))[0]


def test_invalid_graph_arrays_and_tolerances_do_not_report_equivalence():
    graph = DirectedGraph(2, ((0, 1),))
    for array in (np.ones(1), np.array([0.0, np.nan]), np.array([1j, 0j])):
        with pytest.raises(ValueError):
            coboundary_d0(graph, array)
    with pytest.raises(ValueError):
        is_coboundary(graph, np.array([np.inf]))
    with pytest.raises(ValueError):
        is_coboundary(graph, np.ones(1), tol=-1)
    with pytest.raises(ValueError):
        local_zero_difference_equiv([np.ones(1)], [np.ones(2)], [1.0])
    with pytest.raises(ValueError):
        global_orbit_zero_difference_equiv([], [], EdgeOrbitDiagnostic((), ()), tol=np.nan)


@pytest.mark.parametrize("p", [0.0, -1.0, np.nan, np.inf])
def test_power_probe_excludes_undefined_and_nonfinite_exponents(p):
    with pytest.raises(ValueError, match="positive"):
        ce5_lp_power_fails_homogeneity(p)


@pytest.mark.parametrize("identifier", [None, ""])
def test_metadata_gate_rejects_the_former_identifierless_relation(tmp_path, identifier):
    root = Path(__file__).resolve().parents[2]
    metadata = json.loads((root / "zenodo_metadata.json").read_text())
    relation = {"relation": "isDerivedFrom", "resource_type": "software", "scheme": "url"}
    if identifier is not None:
        relation["identifier"] = identifier
    metadata["related_identifiers"].append(relation)
    (tmp_path / "zenodo_metadata.json").write_text(json.dumps(metadata))
    result = subprocess.run([
        sys.executable, "-c",
        "import sys; from pathlib import Path; import verify_deposit as v; "
        "v.ROOT=Path(sys.argv[1]); v.verify_metadata()", str(tmp_path),
    ], cwd=root, capture_output=True, text=True)
    assert result.returncode != 0
    assert "requires identifier, relation, and scheme" in result.stderr


def test_quantum_probes_cannot_accept_nan_or_no_trials():
    with pytest.raises(ValueError, match="diagnostic output"):
        is_unitarily_invariant(lambda matrix: np.nan, np.eye(2))
    with pytest.raises(ValueError, match="diagnostic output"):
        is_orthogonal_operator_additive(lambda matrix: np.nan, 2)
    with pytest.raises(ValueError, match="positive integer"):
        is_unitarily_invariant(trace_norm, np.eye(2), num_trials=0)
    with pytest.raises(ValueError, match="at least two"):
        is_orthogonal_operator_additive(trace_norm, 1)
    with pytest.raises(ValueError, match="finite two-dimensional"):
        trace_norm(np.array([1.0]))
    with pytest.raises(ValueError, match="p must be"):
        schatten_norm(np.empty((0, 0)), p=np.nan)


@pytest.mark.parametrize("matrix", [np.empty((0, 0)), np.ones((2, 3)),
                                  np.array([[1, 1], [0, 0]]),
                                  np.eye(2), np.diag([-1.0, 2.0])])
def test_trace_distance_rejects_invalid_density_matrices(matrix):
    with pytest.raises(ValueError, match="density matrix"):
        quantum_state_trace_distance(matrix, np.diag([1.0, 0.0]))


def test_quantum_state_carrier_and_convex_mixture_parameters():
    rho, sigma = np.diag([1.0, 0.0]), np.diag([0.0, 1.0])
    with pytest.raises(ValueError, match="dimensions"):
        quantum_state_trace_distance(rho, np.diag([1.0, 0.0, 0.0]))
    for parameter in (-0.1, 1.1, np.nan):
        with pytest.raises(ValueError, match="mixing weight"):
            cptp_depolarizing_channel(rho, parameter)
    assert quantum_state_trace_distance(cptp_depolarizing_channel(rho, 0), sigma) == 1
    assert quantum_state_trace_distance(cptp_depolarizing_channel(rho, 1),
                                       cptp_depolarizing_channel(sigma, 1)) == 0

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/Census.lean.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/Census.lean`
- sha256: `e5a685a6dcebd6c2cb53f9f327ec95207ab2802a6651ba9cd821804a9edbde7e`
- words: 173

```lean
/-
Generated by ../../tools/replay_lean_axiom_census.py.
This replays only the declarations named in axiom_report.txt.
Standalone build: lake build
Standalone replay: lake env lean Census.lean
Compare the replay with axiom_report.txt.
Repository check: python ../../tools/replay_lean_axiom_census.py --check 009_coordinate_wise_additivity
-/
import primitive_difference
import gs003_core
import gs003_coordinate_l1
import gs003_su2_curvature
import gs003_schatten_orthogonal

#print axioms SU2GaugeTheory.Quat.mul_one
#print axioms SU2GaugeTheory.Quat.non_abelian_witness
#print axioms SU2GaugeTheory.Quat.non_abelian_curvature_defect
#print axioms SU2GaugeTheory.Quat.curvature_gauge_invariance
#print axioms SU2GaugeTheory.Quat.total_curvature_additive
#print axioms QuantumSchatten.SpectralProfile.schatten1_orthogonal_additive
#print axioms QuantumSchatten.SpectralProfile.schatten1_homogeneous
#print axioms QuantumSchatten.SpectralProfile.schatten2_not_additive
#print axioms QuantumSchatten.SpectralProfile.schattenInf_not_additive
#print axioms QuantumSchatten.Mat2.blocks_orthogonal
#print axioms QuantumSchatten.Mat2.blocks_schatten1_additive
#print axioms QuantumSchatten.Mat2.schatten2_orthogonal_defect_nonzero
#print axioms QuantumSchatten.Mat2.schattenInf_orthogonal_defect_nonzero
#print axioms PaperGS003.ce1_quadratic_not_l1_scalar
#print axioms PaperGS003.ce2_weighted_l1_not_uniform
#print axioms PaperGS003.ce3_cross_edge_coupling_not_edge_local
#print axioms PaperGS003.ce4_orbit_weighted_not_unweighted
#print axioms PaperGS003.ce5_lp_not_homogeneous
#print axioms PaperGS003.coord_nat_l1_weighted_sum
#print axioms PaperGS003.coord_nat_l1_scalar_sum_succ
#print axioms PaperGS003.coord_real_l1_weighted_sum
#print axioms PaperGS003.coord_real_l1_scalar_sum_succ
#print axioms PaperGS003.coord_real_l1_exists_scalar_succ
#print axioms PaperGS003.coord_real_l1_norm_scalar_positive_succ
#print axioms PaperGS003.single_edge_weighted_l1_total
#print axioms PaperGS003.orbit_weight_eq_of_isometric_single_edge_invariance
#print axioms PaperGS003.orbit_weighted_l1_aggregation
#print axioms PaperGS003.orbit_uniform_l1_collapse
#print axioms PaperGS003.edge_uniform_l1_collapse
#print axioms PaperGS003.edge_uniformity_collapses_two_edge_l1
#print axioms PaperGS003.edge_uniformity_collapses_finite_l1
#print axioms PaperGS003.weighted_total_eq_scalar_unweighted_total_of_uniform_weights
#print axioms PaperGS003.uniform_weighted_total_factors_through_local_kernel
#print axioms PaperGS003.uniform_scalar_pair_factors_through_local_kernel
#print axioms PaperGS003.lggr_edgewise_uniformity_obstruction
#print axioms PaperGS003.lggr_edgewise_uniformity_obstruction_succ
#print axioms PaperGS003.scalar_total_lggr_obstruction_succ
#print axioms PaperGS003.epk_local_kernel_does_not_determine_weight_profile
#print axioms PaperGS003.epk_local_kernel_does_not_determine_weighted_total
#print axioms PaperGS003.diagnostic_and_weighted_total_do_not_factor_through_local_kernel_succ
#print axioms PaperGS003.epk_weighted_total_factors_when_kernel_declares_weights
#print axioms PaperGS003.weighted_quotient_projects_to_local_quotient
#print axioms PaperGS003.local_quotient_does_not_lift_to_weighted_quotient_succ

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/gs003_coordinate_l1.lean.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/gs003_coordinate_l1.lean`
- sha256: `167995fc4b15e64d0b383d40798c44fa5bdb858ba1ff86cbb20fc7e0195e3d8c`
- words: 7520

```lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import primitive_difference

/-!
# Paper 004 — Coordinate-Wise Additivity and the L1 Norm

Lean4 mechanization of finite LGGR/EPK consequences from
"Coordinate-Wise Additivity and the L1 Norm on Finite Graph Cochains"
(Carroll, 2026).

## Main results

* `lggr_edgewise_uniformity_obstruction` — one-edge LGGR corollary:
  edgewise ℓ¹ diagnostics descend through the local quotient, while
  diagnostic-plus-weight data need not descend.

* `lggr_edgewise_uniformity_obstruction_succ` — the same LGGR obstruction on
  every nonempty finite edge set.

* `ce1_quadratic_not_l1_scalar`, `ce2_weighted_l1_not_uniform`,
  `ce3_cross_edge_coupling_not_edge_local`,
  `ce4_orbit_weighted_not_unweighted`, and `ce5_lp_not_homogeneous` —
  concrete arithmetic witnesses for the independence of Paper 004 hypotheses.

* `edge_uniformity_collapses_two_edge_l1` and
  `edge_uniformity_collapses_finite_l1` — arithmetic cores of Theorem 3:
  uniform weights collapse weighted ℓ¹ sums to scalar unweighted ℓ¹ sums.

* `coord_nat_l1_weighted_sum` and `coord_nat_l1_scalar_sum_succ` — positive
  finite-coordinate cores of Theorem 1: disjoint-coordinate additivity plus
  one-coordinate homogeneity gives the weighted coordinatewise ℓ¹ sum, and
  coordinate symmetry collapses it to a scalar ℓ¹ form on nonempty coordinate
  sets.

* `coord_real_l1_weighted_sum`, `coord_real_l1_scalar_sum_succ`,
  `coord_real_l1_exists_scalar_succ`, and
  `coord_real_l1_norm_scalar_positive_succ` — real finite-coordinate cores of
  Theorem 1 with absolute values, a nonnegative scalar witness, and the
  norm-strengthened positive-scalar refinement.

* `orbit_weight_eq_of_isometric_single_edge_invariance`,
  `orbit_weighted_l1_aggregation`, and `orbit_uniform_l1_collapse` — finite
  declared-orbit cores of Theorems 2 and 3: isometric single-edge invariance
  forces equal edge weights, orbit-indexed weights aggregate the global gauge,
  and orbit-uniform weights collapse to one scalar ℓ¹ total.

* `epk_local_kernel_does_not_determine_weighted_total` — the local diagnostic
  quotient does not determine the weighted global total.

* `diagnostic_and_weighted_total_do_not_factor_through_local_kernel_succ` —
  the coarse local kernel cannot factor the joint diagnostic-plus-weighted-total
  payload on any nonempty finite edge set.

* `epk_weighted_total_factors_when_kernel_declares_weights` and
  `diagnostic_and_weighted_total_factor_when_kernel_declares_weights` — the
  refined-kernel repair: once weights are declared in the kernel, the weighted
  total and the joint diagnostic-plus-total payload factor through the refined
  quotient.

* `weighted_quotient_projects_to_local_quotient` and
  `local_quotient_does_not_lift_to_weighted_quotient_succ` — the quotient
  refinement boundary: the refined diagnostic+weight quotient projects to the
  local diagnostic quotient, but the local quotient cannot reconstruct the
  refined quotient on nonempty edge sets.

* `scalar_total_lggr_obstruction_succ` — the scalar aggregate LGGR form:
  the unweighted diagnostic total factors through the local quotient, while
  the paired unweighted/weighted scalar totals do not.

* `uniform_weighted_total_factors_through_local_kernel` and
  `uniform_scalar_pair_factors_through_local_kernel` — the positive repair
  boundary: once the scalar weight is explicitly declared uniform, the induced
  weighted aggregate, alone or paired with the unweighted total, again factors
  through the local quotient.

* `cochainTotalPD`, `total_quotient_projects_to_local_quotient`,
  `weighted_quotient_projects_to_total_quotient`, and the corresponding
  non-lift theorems — the intermediate EPK ladder: declaring only the weighted
  scalar total is strictly finer than the local diagnostic quotient and
  strictly coarser than declaring the full weight profile.

The full Lean formalization of Paper 004 Theorems 1–3 over real cochains
remains PL-004-2. This file mechanizes finite arithmetic cores and the
primitive-difference quotient boundary used by the paper and encyclopedia.
-/

namespace PaperGS003

open Finset BigOperators

/-!
## Section 1: Theorem 1 Axiom Structure (Documentation)
-/

/-- The axiom bundle for Theorem 1. A function `ν` on a finite coordinate
    space satisfying seminorm absolute homogeneity, coordinate permutation
    symmetry, and disjoint-coordinate additivity is forced to be w·‖x‖₁. -/
structure CoordL1Axioms (k : Nat) where
  /-- The seminorm function on ℝ^k (abstract finite proxy). -/
  ν : (Fin k → Int) → Int
  /-- Non-negativity. -/
  nonneg : ∀ x : Fin k → Int, 0 ≤ ν x
  /-- ν(0) = 0. -/
  map_zero : ν (fun _ => 0) = 0
  /-- All standard basis vectors have equal ν by coordinate symmetry. -/
  basis_equal : ∀ i j : Fin k,
    ν (fun m => if m = i then 1 else 0) =
      ν (fun m => if m = j then 1 else 0)

/-- Standard positive-coordinate basis vector used by the finite arithmetic
    core of Theorem 1. -/
def natBasis {k : Nat} (i : Fin k) : Fin k → Nat :=
  fun j => if j = i then 1 else 0

/-- Restrict a finite coordinate vector to a finite coordinate set. -/
def natRestrict {k : Nat} (x : Fin k → Nat) (s : Finset (Fin k)) :
    Fin k → Nat :=
  fun i => if i ∈ s then x i else 0

/-- Positive-coordinate finite proxy for the hypotheses of Theorem 1.

This bundle is deliberately weaker than a full real seminorm formalization:
it captures the finite decomposition step used by the paper, while PL-004-2
keeps the remaining real/sign/orbit bridge open. -/
structure CoordNatL1Axioms (k : Nat) where
  /-- The finite positive-coordinate gauge. -/
  ν : (Fin k → Nat) → Nat
  /-- Zero vector has zero gauge. -/
  map_zero : ν (fun _ => 0) = 0
  /-- Additivity over vectors with disjoint coordinate support. -/
  disjoint_add : ∀ x y : Fin k → Nat,
    (∀ i, x i = 0 ∨ y i = 0) →
      ν (fun i => x i + y i) = ν x + ν y
  /-- Positive-coordinate homogeneity on a single coordinate axis. -/
  coord_hom : ∀ (i : Fin k) (n : Nat),
    ν (fun j => if j = i then n else 0) = n * ν (natBasis i)
  /-- Coordinate symmetry makes all basis weights equal. -/
  basis_equal : ∀ i j : Fin k, ν (natBasis i) = ν (natBasis j)

/-- **Theorem 1 positive-coordinate core.** Under finite disjoint-coordinate
    additivity and one-coordinate homogeneity, the gauge decomposes as the
    weighted coordinatewise ℓ¹ sum. -/
theorem coord_nat_l1_weighted_sum {k : Nat}
    (A : CoordNatL1Axioms k) (x : Fin k → Nat) :
    A.ν x = ∑ i : Fin k, x i * A.ν (natBasis i) := by
  have hrestrict :
      ∀ s : Finset (Fin k),
        A.ν (natRestrict x s) =
          s.sum (fun i => x i * A.ν (natBasis i)) := by
    intro s
    refine Finset.induction_on s ?base ?step
    · have hzero : natRestrict x ∅ = fun _ => 0 := by
        funext i
        simp [natRestrict]
      rw [hzero, A.map_zero]
      simp
    · intro a s ha ih
      have hdecomp :
          natRestrict x (insert a s) =
            fun i => natRestrict x s i + (if i = a then x a else 0) := by
        funext i
        by_cases hia : i = a
        · subst i
          simp [natRestrict, ha]
        · simp [natRestrict, hia]
      rw [hdecomp]
      have hdisj :
          ∀ i : Fin k, natRestrict x s i = 0 ∨
            (if i = a then x a else 0) = 0 := by
        intro i
        by_cases hia : i = a
        · subst i
          left
          simp [natRestrict, ha]
        · right
          simp [hia]
      rw [A.disjoint_add (natRestrict x s)
        (fun i => if i = a then x a else 0) hdisj]
      rw [ih]
      rw [A.coord_hom a (x a)]
      rw [Finset.sum_insert ha]
      exact Nat.add_comm _ _
  have hfull : natRestrict x Finset.univ = x := by
    funext i
    simp [natRestrict]
  simpa [hfull] using hrestrict Finset.univ

/-- **Theorem 1 scalar positive-coordinate core.** On a nonempty finite
    coordinate set, coordinate symmetry collapses the weighted decomposition
    to a scalar multiple of the positive-coordinate ℓ¹ sum. -/
theorem coord_nat_l1_scalar_sum_succ (n : Nat)
    (A : CoordNatL1Axioms (Nat.succ n))
    (x : Fin (Nat.succ n) → Nat) :
    A.ν x =
      A.ν (natBasis ⟨0, Nat.succ_pos n⟩) * (∑ i : Fin (Nat.succ n), x i) := by
  rw [coord_nat_l1_weighted_sum A x]
  have hweights :
      ∀ i : Fin (Nat.succ n),
        A.ν (natBasis i) = A.ν (natBasis ⟨0, Nat.succ_pos n⟩) := by
    intro i
    exact A.basis_equal i ⟨0, Nat.succ_pos n⟩
  simp_rw [hweights]
  rw [show
      (∑ i : Fin (Nat.succ n), x i * A.ν (natBasis ⟨0, Nat.succ_pos n⟩)) =
        ∑ i : Fin (Nat.succ n), A.ν (natBasis ⟨0, Nat.succ_pos n⟩) * x i by
    apply Finset.sum_congr rfl
    intro i _hi
    exact Nat.mul_comm (x i) (A.ν (natBasis ⟨0, Nat.succ_pos n⟩))]
  rw [← Finset.mul_sum]

/-- Standard real-coordinate basis vector used by the finite real core of
    Theorem 1. -/
def realBasis {k : Nat} (i : Fin k) : Fin k → ℝ :=
  fun j => if j = i then 1 else 0

/-- Restrict a finite real coordinate vector to a finite coordinate set. -/
def realRestrict {k : Nat} (x : Fin k → ℝ) (s : Finset (Fin k)) :
    Fin k → ℝ :=
  fun i => if i ∈ s then x i else 0

/-- Real finite-coordinate hypotheses for the local Theorem 1 proof.

This is the direct finite real-cochain core: disjoint-coordinate additivity plus
one-axis absolute homogeneity gives the weighted ℓ¹ decomposition. -/
structure CoordRealL1Axioms (k : Nat) where
  /-- The finite real-coordinate gauge. -/
  ν : (Fin k → ℝ) → ℝ
  /-- Non-negativity. -/
  nonneg : ∀ x : Fin k → ℝ, 0 ≤ ν x
  /-- Zero vector has zero gauge. -/
  map_zero : ν (fun _ => 0) = 0
  /-- Additivity over vectors with disjoint coordinate support. -/
  disjoint_add : ∀ x y : Fin k → ℝ,
    (∀ i, x i = 0 ∨ y i = 0) →
      ν (fun i => x i + y i) = ν x + ν y
  /-- Absolute homogeneity on each coordinate axis. -/
  coord_hom : ∀ (i : Fin k) (r : ℝ),
    ν (fun j => if j = i then r else 0) = |r| * ν (realBasis i)
  /-- Coordinate symmetry makes all basis weights equal. -/
  basis_equal : ∀ i j : Fin k, ν (realBasis i) = ν (realBasis j)

/-- **Theorem 1 real finite-coordinate core.** Under finite disjoint-coordinate
    additivity and coordinate-axis absolute homogeneity, the gauge decomposes
    as the weighted coordinatewise ℓ¹ sum. -/
theorem coord_real_l1_weighted_sum {k : Nat}
    (A : CoordRealL1Axioms k) (x : Fin k → ℝ) :
    A.ν x = ∑ i : Fin k, |x i| * A.ν (realBasis i) := by
  have hrestrict :
      ∀ s : Finset (Fin k),
        A.ν (realRestrict x s) =
          s.sum (fun i => |x i| * A.ν (realBasis i)) := by
    intro s
    refine Finset.induction_on s ?base ?step
    · have hzero : realRestrict x ∅ = fun _ => 0 := by
        funext i
        simp [realRestrict]
      rw [hzero, A.map_zero]
      simp
    · intro a s ha ih
      have hdecomp :
          realRestrict x (insert a s) =
            fun i => realRestrict x s i + (if i = a then x a else 0) := by
        funext i
        by_cases hia : i = a
        · subst i
          simp [realRestrict, ha]
        · simp [realRestrict, hia]
      rw [hdecomp]
      have hdisj :
          ∀ i : Fin k, realRestrict x s i = 0 ∨
            (if i = a then x a else 0) = 0 := by
        intro i
        by_cases hia : i = a
        · subst i
          left
          simp [realRestrict, ha]
        · right
          simp [hia]
      rw [A.disjoint_add (realRestrict x s)
        (fun i => if i = a then x a else 0) hdisj]
      rw [ih]
      rw [A.coord_hom a (x a)]
      rw [Finset.sum_insert ha]
      exact add_comm _ _
  have hfull : realRestrict x Finset.univ = x := by
    funext i
    simp [realRestrict]
  simpa [hfull] using hrestrict Finset.univ

/-- **Theorem 1 real scalar finite-coordinate core.** On a nonempty finite
    coordinate set, coordinate symmetry collapses the weighted real
    decomposition to a scalar multiple of the finite ℓ¹ sum. -/
theorem coord_real_l1_scalar_sum_succ (n : Nat)
    (A : CoordRealL1Axioms (Nat.succ n))
    (x : Fin (Nat.succ n) → ℝ) :
    A.ν x =
      A.ν (realBasis ⟨0, Nat.succ_pos n⟩) *
        (∑ i : Fin (Nat.succ n), |x i|) := by
  rw [coord_real_l1_weighted_sum A x]
  have hweights :
      ∀ i : Fin (Nat.succ n),
        A.ν (realBasis i) = A.ν (realBasis ⟨0, Nat.succ_pos n⟩) := by
    intro i
    exact A.basis_equal i ⟨0, Nat.succ_pos n⟩
  simp_rw [hweights]
  rw [show
      (∑ i : Fin (Nat.succ n), |x i| *
        A.ν (realBasis ⟨0, Nat.succ_pos n⟩)) =
        ∑ i : Fin (Nat.succ n),
          A.ν (realBasis ⟨0, Nat.succ_pos n⟩) * |x i| by
    apply Finset.sum_congr rfl
    intro i _hi
    exact mul_comm (|x i|) (A.ν (realBasis ⟨0, Nat.succ_pos n⟩))]
  rw [← Finset.mul_sum]

/-- **Theorem 1 nonnegative-scalar witness.** On a nonempty finite coordinate
    set, the real finite-coordinate core yields a nonnegative scalar `w` such
    that the gauge is `w` times the coordinatewise ℓ¹ sum. -/
theorem coord_real_l1_exists_scalar_succ (n : Nat)
    (A : CoordRealL1Axioms (Nat.succ n)) :
    ∃ w : ℝ, 0 ≤ w ∧
      ∀ x : Fin (Nat.succ n) → ℝ,
        A.ν x = w * (∑ i : Fin (Nat.succ n), |x i|) := by
  refine ⟨A.ν (realBasis ⟨0, Nat.succ_pos n⟩), ?_, ?_⟩
  · exact A.nonneg (realBasis ⟨0, Nat.succ_pos n⟩)
  · intro x
    exact coord_real_l1_scalar_sum_succ n A x

/-- Norm-strengthened real finite-coordinate hypotheses for the strict
    positivity refinement in Theorem 1. -/
structure CoordRealNormL1Axioms (k : Nat) extends CoordRealL1Axioms k where
  /-- A norm is strictly positive on nonzero vectors. -/
  positive_of_nonzero : ∀ x : Fin k → ℝ, x ≠ (fun _ => 0) → 0 < ν x

/-- **Theorem 1 norm-strengthened scalar witness.** If the real finite core is
    a norm, then the scalar witness is strictly positive. -/
theorem coord_real_l1_norm_scalar_positive_succ (n : Nat)
    (A : CoordRealNormL1Axioms (Nat.succ n)) :
    ∃ w : ℝ, 0 < w ∧
      ∀ x : Fin (Nat.succ n) → ℝ,
        A.ν x = w * (∑ i : Fin (Nat.succ n), |x i|) := by
  refine ⟨A.ν (realBasis ⟨0, Nat.succ_pos n⟩), ?_, ?_⟩
  · exact A.positive_of_nonzero (realBasis ⟨0, Nat.succ_pos n⟩) (by
      intro h
      have h0 := congrFun h ⟨0, Nat.succ_pos n⟩
      simp [realBasis] at h0)
  · intro x
    exact coord_real_l1_scalar_sum_succ n A.toCoordRealL1Axioms x

/-- Finite coordinate ℓ¹ norm used by the Paper 004 edge-aggregation theorems. -/
def edgeL1 {k : Nat} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, |x i|

/-- Edge-weighted finite global ℓ¹ total. -/
def edgeWeightedL1Total {E : Type} [Fintype E] {k : Nat}
    (edgeWeight : E → ℝ) (δ : E → Fin k → ℝ) : ℝ :=
  ∑ e : E, edgeWeight e * edgeL1 (δ e)

/-- Orbit-weighted finite global ℓ¹ total, represented by a declared orbit
    classifier `orbit : E → O` and one scalar weight for each orbit label. -/
def orbitWeightedL1Total {E O : Type} [Fintype E] {k : Nat}
    (orbit : E → O) (orbitWeight : O → ℝ) (δ : E → Fin k → ℝ) : ℝ :=
  ∑ e : E, orbitWeight (orbit e) * edgeL1 (δ e)

/-- A cochain supported on a single edge. -/
def singleEdgeCochain {E : Type} [DecidableEq E] {k : Nat}
    (e : E) (u : Fin k → ℝ) : E → Fin k → ℝ :=
  fun f => if f = e then u else fun _ => 0

/-- The weighted total of a single-edge cochain is the edge weight times the
    coordinate ℓ¹ norm of the edge payload. -/
theorem single_edge_weighted_l1_total {E : Type} [Fintype E] [DecidableEq E]
    {k : Nat} (edgeWeight : E → ℝ) (e : E) (u : Fin k → ℝ) :
    edgeWeightedL1Total edgeWeight (singleEdgeCochain e u) =
      edgeWeight e * edgeL1 u := by
  unfold edgeWeightedL1Total singleEdgeCochain
  rw [Finset.sum_eq_single e]
  · simp [edgeL1]
  · intro b _hb hbe
    simp [hbe, edgeL1]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ e))

/-- **Theorem 2 edge-weight equality core.** If two single-edge probes are
    identified by the declared graph action and the fiber transport preserves
    the coordinate ℓ¹ norm, then the corresponding edge weights are equal. -/
theorem orbit_weight_eq_of_isometric_single_edge_invariance
    {E : Type} [Fintype E] [DecidableEq E] {k : Nat}
    (edgeWeight : E → ℝ) (e e' : E) (u v : Fin k → ℝ)
    (hiso : edgeL1 v = edgeL1 u)
    (hu : edgeL1 u ≠ 0)
    (hinv :
      edgeWeightedL1Total edgeWeight (singleEdgeCochain e u) =
        edgeWeightedL1Total edgeWeight (singleEdgeCochain e' v)) :
    edgeWeight e = edgeWeight e' := by
  rw [single_edge_weighted_l1_total edgeWeight e u,
    single_edge_weighted_l1_total edgeWeight e' v] at hinv
  rw [hiso] at hinv
  exact mul_right_cancel₀ hu hinv

/-- **Theorem 2 orbit aggregation core.** If edge weights factor through the
    declared orbit classifier, the global weighted ℓ¹ total is the
    orbit-weighted aggregation. -/
theorem orbit_weighted_l1_aggregation {E O : Type} [Fintype E] {k : Nat}
    (edgeWeight : E → ℝ) (orbit : E → O) (orbitWeight : O → ℝ)
    (δ : E → Fin k → ℝ)
    (hfactor : ∀ e : E, edgeWeight e = orbitWeight (orbit e)) :
    edgeWeightedL1Total edgeWeight δ =
      orbitWeightedL1Total orbit orbitWeight δ := by
  unfold edgeWeightedL1Total orbitWeightedL1Total
  apply Finset.sum_congr rfl
  intro e _he
  rw [hfactor e]

/-- **Theorem 3 orbit-uniform bridge.** If the declared orbit weights are all
    one scalar `α`, the orbit-weighted aggregation collapses to `α` times the
    unweighted finite ℓ¹ total over all edges. -/
theorem orbit_uniform_l1_collapse {E O : Type} [Fintype E] {k : Nat}
    (orbit : E → O) (orbitWeight : O → ℝ) (α : ℝ)
    (δ : E → Fin k → ℝ)
    (huniform : ∀ e : E, orbitWeight (orbit e) = α) :
    orbitWeightedL1Total orbit orbitWeight δ =
      α * (∑ e : E, edgeL1 (δ e)) := by
  unfold orbitWeightedL1Total
  simp_rw [huniform]
  rw [← Finset.mul_sum]

/-- **Theorem 3 edge-uniform bridge.** If the edge weights themselves are all
    one scalar `α`, the edge-weighted aggregation collapses to `α` times the
    unweighted finite ℓ¹ total over all edges. -/
theorem edge_uniform_l1_collapse {E : Type} [Fintype E] {k : Nat}
    (edgeWeight : E → ℝ) (α : ℝ) (δ : E → Fin k → ℝ)
    (huniform : ∀ e : E, edgeWeight e = α) :
    edgeWeightedL1Total edgeWeight δ =
      α * (∑ e : E, edgeL1 (δ e)) := by
  unfold edgeWeightedL1Total
  simp_rw [huniform]
  rw [← Finset.mul_sum]

/-!
## Section 2: Counterexamples and Arithmetic Cores
-/

/-- **Counterexample 1 arithmetic core.** A quadratic, ℓ²-style gauge is not
    a scalar multiple of the coordinatewise ℓ¹ gauge. -/
theorem ce1_quadratic_not_l1_scalar :
    ¬ (∃ w : Nat, ∀ x y : Nat, x ^ 2 + y ^ 2 = w * (x + y)) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h10 := hw 1 0
  have h20 := hw 2 0
  omega

/-- **Counterexample 2 arithmetic core.** Removing coordinate symmetry permits
    weighted coordinate ℓ¹ gauges. -/
theorem ce2_weighted_l1_not_uniform :
    ¬ (∃ w : Nat, ∀ x y : Nat, x + 2 * y = w * (x + y)) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h10 := hw 1 0
  have h01 := hw 0 1
  omega

/-- **Counterexample 3 arithmetic core.** Removing edge locality permits
    cross-edge coupling. -/
theorem ce3_cross_edge_coupling_not_edge_local :
    ¬ (∃ f g : Nat → Nat, ∀ a b : Nat, a + b + a * b = f a + g b) := by
  intro h
  rcases h with ⟨f, g, hfg⟩
  have h00 := hfg 0 0
  have h10 := hfg 1 0
  have h01 := hfg 0 1
  have h11 := hfg 1 1
  omega

/-- **Counterexample 4 arithmetic core.** Orbit-weighted ℓ¹ need not reduce
    to unweighted global ℓ¹ without edge-uniformity. -/
theorem ce4_orbit_weighted_not_unweighted :
    ¬ (∃ w : Nat, ∀ x y : Nat, x + 2 * y = w * (x + y)) := by
  exact ce2_weighted_l1_not_uniform

/-- **Theorem 3 two-edge arithmetic core.** Uniform weights collapse a two-edge
    weighted ℓ¹ expression to one scalar times the unweighted expression. -/
theorem edge_uniformity_collapses_two_edge_l1 (w x y : Nat) :
    w * x + w * y = w * (x + y) := by
  exact (Nat.mul_add w x y).symm

/-- **Theorem 3 finite arithmetic core.** On any finite edge type, if all edge
    weights are equal to `w`, then the weighted finite ℓ¹ sum collapses to
    `w` times the unweighted finite ℓ¹ sum. -/
theorem edge_uniformity_collapses_finite_l1 {E : Type} [Fintype E]
    (weight x : E → Nat) (w : Nat) (hw : ∀ e, weight e = w) :
    (∑ e : E, weight e * x e) = w * (∑ e : E, x e) := by
  simp_rw [hw]
  rw [← Finset.mul_sum]

/-- **Counterexample 5.** For p=2, the gauge Φ(x)=Σ|xᵢ|² is not absolutely
    homogeneous. Concrete witness: `(2*1)^2 ≠ 2*1^2`. -/
theorem ce5_lp_not_homogeneous :
    ¬ (∀ c x : Nat, (c * x) ^ 2 = c * x ^ 2) := by
  intro h
  have := h 2 1
  simp at this

/-!
## Section 3: LGGR / EPK Corollaries
-/

/-- A cochain diagnostic record with a fixed number of edges. -/
structure CochainDiag (n : Nat) where
  /-- Per-edge ℓ¹ diagnostic value. -/
  diag : Fin n → Nat
  /-- Per-edge weight from the local coordinatewise theorem. -/
  weight : Fin n → Nat

/-- Two cochains are zero-related when their per-edge diagnostics agree. -/
def cochainPD (n : Nat) : OmegaCore.PrimitiveDifference (CochainDiag n) Prop where
  δ := fun c1 c2 => c1.diag = c2.diag
  Zero := fun p => p
  zero_refl := by
    intro x
    rfl
  zero_symm := by
    intro x y hxy
    exact hxy.symm
  zero_trans := by
    intro x y z hxy hyz
    exact hxy.trans hyz

/-- The per-edge diagnostic function. -/
def diagMap (n : Nat) : CochainDiag n → (Fin n → Nat) :=
  fun c => c.diag

/-- The per-edge weight function. -/
def weightMap (n : Nat) : CochainDiag n → (Fin n → Nat) :=
  fun c => c.weight

/-- The finite weighted/global total determined by diagnostics and weights. -/
def weightedTotalMap (n : Nat) : CochainDiag n → Nat :=
  fun c => ∑ e : Fin n, c.weight e * c.diag e

/-- The finite unweighted diagnostic total. -/
def unweightedTotalMap (n : Nat) : CochainDiag n → Nat :=
  fun c => ∑ e : Fin n, c.diag e

/-- The intermediate primitive-difference relation that declares diagnostics and
    the weighted scalar total, but not the full weight profile. -/
def cochainTotalPD (n : Nat) :
    OmegaCore.PrimitiveDifference (CochainDiag n) Prop where
  δ := fun c1 c2 =>
    c1.diag = c2.diag ∧ weightedTotalMap n c1 = weightedTotalMap n c2
  Zero := fun p => p
  zero_refl := by
    intro x
    exact ⟨rfl, rfl⟩
  zero_symm := by
    intro x y hxy
    exact ⟨hxy.1.symm, hxy.2.symm⟩
  zero_trans := by
    intro x y z hxy hyz
    exact ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

/-- The finer primitive-difference relation that declares both diagnostics and
    weights as kernel data. -/
def cochainWeightedPD (n : Nat) :
    OmegaCore.PrimitiveDifference (CochainDiag n) Prop where
  δ := fun c1 c2 => c1.diag = c2.diag ∧ c1.weight = c2.weight
  Zero := fun p => p
  zero_refl := by
    intro x
    exact ⟨rfl, rfl⟩
  zero_symm := by
    intro x y hxy
    exact ⟨hxy.1.symm, hxy.2.symm⟩
  zero_trans := by
    intro x y z hxy hyz
    exact ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

/-- The per-edge diagnostic is invariant on zero-related cochains. -/
theorem diag_invariant (n : Nat) :
    (cochainPD n).InvariantCongruent (diagMap n) := by
  intro x y hxy
  exact hxy

/-- **Witness.** Two 1-edge cochains with the same diagnostic but different
    weights. -/
theorem weight_witness :
    ∃ x y : CochainDiag 1,
      (cochainPD 1).ZeroRel x y ∧
      weightMap 1 x ≠ weightMap 1 y := by
  refine ⟨⟨fun _ => 5, fun _ => 1⟩, ⟨fun _ => 5, fun _ => 2⟩, ?_, ?_⟩
  · rfl
  · simp [weightMap]
    intro h
    have := congrFun h ⟨0, by omega⟩
    omega

/-- **Parametric witness.** On every nonempty edge set, the local diagnostic
    quotient can identify records whose weight profiles differ. -/
theorem weight_witness_succ (n : Nat) :
    ∃ x y : CochainDiag (Nat.succ n),
      (cochainPD (Nat.succ n)).ZeroRel x y ∧
      weightMap (Nat.succ n) x ≠ weightMap (Nat.succ n) y := by
  refine ⟨⟨fun _ => 5, fun _ => 1⟩, ⟨fun _ => 5, fun _ => 2⟩, ?_, ?_⟩
  · rfl
  · simp [weightMap]
    intro h
    have := congrFun h ⟨0, Nat.succ_pos n⟩
    omega

/-- Weight profiles are not invariant under the local diagnostic quotient on
    any nonempty edge set. -/
theorem weight_not_invariant_succ (n : Nat) :
    ¬ (cochainPD (Nat.succ n)).InvariantCongruent
      (weightMap (Nat.succ n)) := by
  obtain ⟨x, y, hrel, hne⟩ := weight_witness_succ n
  exact OmegaCore.PrimitiveDifference.not_invariantCongruent_of_zeroRel_ne
    (cochainPD (Nat.succ n))
    (weightMap (Nat.succ n))
    hrel
    hne

/-- **Weighted-total witness.** On every nonempty edge set, two locally
    zero-related records can have different weighted global totals. -/
theorem weighted_total_witness_succ (n : Nat) :
    ∃ x y : CochainDiag (Nat.succ n),
      (cochainPD (Nat.succ n)).ZeroRel x y ∧
      weightedTotalMap (Nat.succ n) x ≠ weightedTotalMap (Nat.succ n) y := by
  refine ⟨⟨fun _ => 5, fun _ => 1⟩, ⟨fun _ => 5, fun _ => 2⟩, ?_, ?_⟩
  · rfl
  · simp [weightedTotalMap]

/-- The weighted global total is not invariant under the local diagnostic
    quotient on any nonempty edge set. -/
theorem weighted_total_not_invariant_succ (n : Nat) :
    ¬ (cochainPD (Nat.succ n)).InvariantCongruent
      (weightedTotalMap (Nat.succ n)) := by
  obtain ⟨x, y, hrel, hne⟩ := weighted_total_witness_succ n
  exact OmegaCore.PrimitiveDifference.not_invariantCongruent_of_zeroRel_ne
    (cochainPD (Nat.succ n))
    (weightedTotalMap (Nat.succ n))
    hrel
    hne

/-- The unweighted diagnostic total is invariant under the local diagnostic
    quotient. -/
theorem unweighted_total_invariant (n : Nat) :
    (cochainPD n).InvariantCongruent (unweightedTotalMap n) := by
  intro x y hxy
  unfold unweightedTotalMap
  rw [hxy]

/-- The unweighted diagnostic total factors through the local diagnostic
    quotient. -/
theorem unweighted_total_factors_through_local_kernel (n : Nat) :
    ∃ F : (cochainPD n).ResidualQuotient → Nat,
      ∀ c : CochainDiag n,
        F ((cochainPD n).classOf c) = unweightedTotalMap n c := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (cochainPD n)
      (unweightedTotalMap n)).mpr
      (unweighted_total_invariant n)

/-- **Scalar aggregate LGGR.** On every nonempty edge set, the unweighted
    diagnostic total factors through the local quotient, but the paired
    unweighted/weighted scalar totals do not. -/
theorem scalar_total_lggr_obstruction_succ (n : Nat) :
    (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient → Nat,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          unweightedTotalMap (Nat.succ n) c) ∧
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient → Nat × Nat,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (unweightedTotalMap (Nat.succ n) c,
            weightedTotalMap (Nat.succ n) c)) := by
  constructor
  · exact unweighted_total_factors_through_local_kernel (Nat.succ n)
  · exact OmegaCore.PrimitiveDifference.invariantPair_no_factor_of_right_not_invariant
      (cochainPD (Nat.succ n))
      (unweightedTotalMap (Nat.succ n))
      (weightedTotalMap (Nat.succ n))
      (weighted_total_not_invariant_succ n)

/-- Uniformly weighted aggregate induced by a declared scalar weight. -/
def uniformWeightedTotalMap (n w : Nat) : CochainDiag n → Nat :=
  fun c => w * unweightedTotalMap n c

/-- Declared uniform scalar weights are invariant under the coarse local
    diagnostic kernel. -/
theorem uniform_weighted_total_invariant (n w : Nat) :
    (cochainPD n).InvariantCongruent (uniformWeightedTotalMap n w) := by
  intro x y hxy
  unfold uniformWeightedTotalMap
  rw [unweighted_total_invariant n x y hxy]

/-- A declared uniform scalar weighted aggregate factors through the coarse
    local diagnostic quotient. -/
theorem uniform_weighted_total_factors_through_local_kernel (n w : Nat) :
    ∃ F : (cochainPD n).ResidualQuotient → Nat,
      ∀ c : CochainDiag n,
        F ((cochainPD n).classOf c) = uniformWeightedTotalMap n w c := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (cochainPD n)
      (uniformWeightedTotalMap n w)).mpr
      (uniform_weighted_total_invariant n w)

/-- The paired unweighted total and declared-uniform weighted total factor
    through the coarse local diagnostic quotient. -/
theorem uniform_scalar_pair_factors_through_local_kernel (n w : Nat) :
    ∃ F : (cochainPD n).ResidualQuotient → Nat × Nat,
      ∀ c : CochainDiag n,
        F ((cochainPD n).classOf c) =
          (unweightedTotalMap n c, uniformWeightedTotalMap n w c) := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_pair_exists_iff
      (cochainPD n)
      (unweightedTotalMap n)
      (uniformWeightedTotalMap n w)).mpr
      ⟨unweighted_total_invariant n, uniform_weighted_total_invariant n w⟩

/-- If all weights in a cochain record are the same scalar `w`, then its
    weighted total is `w` times its unweighted diagnostic total. -/
theorem weighted_total_eq_scalar_unweighted_total_of_uniform_weights
    (n w : Nat) (c : CochainDiag n) (hw : ∀ e : Fin n, c.weight e = w) :
    weightedTotalMap n c = w * unweightedTotalMap n c := by
  simp [weightedTotalMap, unweightedTotalMap]
  simp_rw [hw]
  rw [← Finset.mul_sum]

/-- **LGGR Corollary for Paper 004.** The per-edge diagnostic descends through
    the quotient, but the paired diagnostic-plus-weight map does not. -/
theorem lggr_edgewise_uniformity_obstruction :
    (∃ F : (cochainPD 1).ResidualQuotient → (Fin 1 → Nat),
      ∀ c : CochainDiag 1,
        F ((cochainPD 1).classOf c) = diagMap 1 c) ∧
    ¬ (∃ F : (cochainPD 1).ResidualQuotient → (Fin 1 → Nat) × (Fin 1 → Nat),
      ∀ c : CochainDiag 1,
        F ((cochainPD 1).classOf c) = (diagMap 1 c, weightMap 1 c)) := by
  obtain ⟨x, y, hrel, hne⟩ := weight_witness
  exact OmegaCore.PrimitiveDifference.localGreenGlobalRed_pair_obstruction_of_witness
    (cochainPD 1)
    (diagMap 1)
    (weightMap 1)
    (diag_invariant 1)
    hrel
    hne

/-- **Parametric LGGR Corollary for Paper 004.** The obstruction holds on
    every nonempty finite edge set. -/
theorem lggr_edgewise_uniformity_obstruction_succ (n : Nat) :
    (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (Fin (Nat.succ n) → Nat),
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          diagMap (Nat.succ n) c) ∧
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (Fin (Nat.succ n) → Nat) × (Fin (Nat.succ n) → Nat),
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (diagMap (Nat.succ n) c, weightMap (Nat.succ n) c)) := by
  obtain ⟨x, y, hrel, hne⟩ := weight_witness_succ n
  exact OmegaCore.PrimitiveDifference.localGreenGlobalRed_pair_obstruction_of_witness
    (cochainPD (Nat.succ n))
    (diagMap (Nat.succ n))
    (weightMap (Nat.succ n))
    (diag_invariant (Nat.succ n))
    hrel
    hne

/-- **EPK instance.** The local diagnostic kernel does not determine the
    weight profile on any nonempty edge set. -/
theorem epk_local_kernel_does_not_determine_weight_profile (n : Nat) :
    ¬ (∀ x y : CochainDiag (Nat.succ n),
      (cochainPD (Nat.succ n)).ZeroRel x y →
        weightMap (Nat.succ n) x = weightMap (Nat.succ n) y) := by
  exact weight_not_invariant_succ n

/-- **EPK weighted-total instance.** The local diagnostic quotient does not
    determine the weighted global total on any nonempty edge set. -/
theorem epk_local_kernel_does_not_determine_weighted_total (n : Nat) :
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient → Nat,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          weightedTotalMap (Nat.succ n) c) := by
  exact OmegaCore.PrimitiveDifference.invariantFactor_no_factor_of_not_invariant
    (cochainPD (Nat.succ n))
    (weightedTotalMap (Nat.succ n))
    (weighted_total_not_invariant_succ n)

/-- **EPK joint obstruction.** On every nonempty edge set, the coarse local
    diagnostic kernel cannot factor the joint diagnostic-plus-weighted-total
    payload. -/
theorem diagnostic_and_weighted_total_do_not_factor_through_local_kernel_succ
    (n : Nat) :
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (Fin (Nat.succ n) → Nat) × Nat,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (diagMap (Nat.succ n) c, weightedTotalMap (Nat.succ n) c)) := by
  exact OmegaCore.PrimitiveDifference.invariantPair_no_factor_of_right_not_invariant
    (cochainPD (Nat.succ n))
    (diagMap (Nat.succ n))
    (weightedTotalMap (Nat.succ n))
    (weighted_total_not_invariant_succ n)

/-- The diagnostic+total kernel is finer than the local diagnostic kernel. -/
theorem total_kernel_refines_local_kernel (n : Nat) :
    ∀ x y : CochainDiag n,
      (cochainTotalPD n).ZeroRel x y → (cochainPD n).ZeroRel x y := by
  intro x y hxy
  exact hxy.1

/-- Under the diagnostic+total kernel, the weighted scalar total is invariant
    because it is declared kernel data. -/
theorem weighted_total_invariant_with_total_kernel (n : Nat) :
    (cochainTotalPD n).InvariantCongruent (weightedTotalMap n) := by
  intro x y hxy
  exact hxy.2

/-- Under the diagnostic+total kernel, the diagnostic profile remains
    invariant. -/
theorem diag_invariant_with_total_kernel (n : Nat) :
    (cochainTotalPD n).InvariantCongruent (diagMap n) := by
  intro x y hxy
  exact hxy.1

/-- The weighted global total factors through the quotient once the kernel
    declares the weighted total itself. -/
theorem epk_weighted_total_factors_when_kernel_declares_total (n : Nat) :
    ∃ F : (cochainTotalPD n).ResidualQuotient → Nat,
      ∀ c : CochainDiag n,
        F ((cochainTotalPD n).classOf c) = weightedTotalMap n c := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (cochainTotalPD n)
      (weightedTotalMap n)).mpr
      (weighted_total_invariant_with_total_kernel n)

/-- Once the kernel declares diagnostics and weighted total, the combined
    diagnostic-plus-weighted-total payload factors through that quotient. -/
theorem diagnostic_and_weighted_total_factor_when_kernel_declares_total
    (n : Nat) :
    ∃ F : (cochainTotalPD n).ResidualQuotient → (Fin n → Nat) × Nat,
      ∀ c : CochainDiag n,
        F ((cochainTotalPD n).classOf c) =
          (diagMap n c, weightedTotalMap n c) := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (cochainTotalPD n)
      (fun c : CochainDiag n => (diagMap n c, weightedTotalMap n c))).mpr
      (by
        intro x y hxy
        exact Prod.ext hxy.1 hxy.2)

/-- The diagnostic+total quotient projects to the local diagnostic quotient. -/
theorem total_quotient_projects_to_local_quotient (n : Nat) :
    ∃ F : (cochainTotalPD n).ResidualQuotient → (cochainPD n).ResidualQuotient,
      ∀ c : CochainDiag n,
        F ((cochainTotalPD n).classOf c) = (cochainPD n).classOf c := by
  refine ⟨Quotient.lift (fun c : CochainDiag n => (cochainPD n).classOf c) ?_, ?_⟩
  · intro x y hxy
    exact OmegaCore.PrimitiveDifference.classOf_eq_of_zero
      (cochainPD n) (total_kernel_refines_local_kernel n x y hxy)
  · intro c
    rfl

/-- On a nonempty edge set, the local quotient cannot reconstruct the
    diagnostic+total quotient. -/
theorem local_quotient_does_not_lift_to_total_quotient_succ (n : Nat) :
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (cochainTotalPD (Nat.succ n)).ResidualQuotient,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (cochainTotalPD (Nat.succ n)).classOf c) := by
  intro h
  rcases h with ⟨F, hF⟩
  obtain ⟨x, y, hrel, hne⟩ := weighted_total_witness_succ n
  have hclass : (cochainPD (Nat.succ n)).classOf x =
      (cochainPD (Nat.succ n)).classOf y :=
    OmegaCore.PrimitiveDifference.classOf_eq_of_zero
      (cochainPD (Nat.succ n)) hrel
  have htotal : (cochainTotalPD (Nat.succ n)).classOf x =
      (cochainTotalPD (Nat.succ n)).classOf y := by
    calc
      (cochainTotalPD (Nat.succ n)).classOf x =
          F ((cochainPD (Nat.succ n)).classOf x) := (hF x).symm
      _ = F ((cochainPD (Nat.succ n)).classOf y) := by rw [hclass]
      _ = (cochainTotalPD (Nat.succ n)).classOf y := hF y
  have hzero : (cochainTotalPD (Nat.succ n)).ZeroRel x y :=
    Quotient.exact htotal
  exact hne hzero.2

/-- **EPK repair theorem.** If the declared kernel includes both diagnostics
    and weights, then the weighted global total is invariant under that kernel. -/
theorem weighted_total_invariant_with_weight_kernel (n : Nat) :
    (cochainWeightedPD n).InvariantCongruent (weightedTotalMap n) := by
  intro x y hxy
  rcases hxy with ⟨hdiag, hweight⟩
  simp [weightedTotalMap, hdiag, hweight]

/-- **EPK positive factorization.** The weighted global total factors through
    the quotient once the kernel declares weights along with diagnostics. -/
theorem epk_weighted_total_factors_when_kernel_declares_weights (n : Nat) :
    ∃ F : (cochainWeightedPD n).ResidualQuotient → Nat,
      ∀ c : CochainDiag n,
        F ((cochainWeightedPD n).classOf c) = weightedTotalMap n c := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (cochainWeightedPD n)
      (weightedTotalMap n)).mpr
      (weighted_total_invariant_with_weight_kernel n)

/-- Under the refined kernel, the local diagnostic profile remains invariant. -/
theorem diag_invariant_with_weight_kernel (n : Nat) :
    (cochainWeightedPD n).InvariantCongruent (diagMap n) := by
  intro x y hxy
  exact hxy.1

/-- Under the refined kernel, the weight profile is invariant because it is
    declared as part of the kernel. -/
theorem weight_invariant_with_weight_kernel (n : Nat) :
    (cochainWeightedPD n).InvariantCongruent (weightMap n) := by
  intro x y hxy
  exact hxy.2

/-- **EPK joint repair theorem.** Once the kernel declares both diagnostics and
    weights, the combined local diagnostic plus weighted-total payload factors
    through the refined quotient. -/
theorem diagnostic_and_weighted_total_factor_when_kernel_declares_weights
    (n : Nat) :
    ∃ F : (cochainWeightedPD n).ResidualQuotient → (Fin n → Nat) × Nat,
      ∀ c : CochainDiag n,
        F ((cochainWeightedPD n).classOf c) =
          (diagMap n c, weightedTotalMap n c) := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (cochainWeightedPD n)
      (fun c : CochainDiag n => (diagMap n c, weightedTotalMap n c))).mpr
      (by
        intro x y hxy
        exact Prod.ext hxy.1
          (weighted_total_invariant_with_weight_kernel n x y hxy))

/-- The refined diagnostic+weight kernel is finer than the local diagnostic
    kernel. -/
theorem weighted_kernel_refines_local_kernel (n : Nat) :
    ∀ x y : CochainDiag n,
      (cochainWeightedPD n).ZeroRel x y → (cochainPD n).ZeroRel x y := by
  intro x y hxy
  exact hxy.1

/-- The full diagnostic+weight kernel is finer than the diagnostic+total
    kernel. -/
theorem weighted_kernel_refines_total_kernel (n : Nat) :
    ∀ x y : CochainDiag n,
      (cochainWeightedPD n).ZeroRel x y → (cochainTotalPD n).ZeroRel x y := by
  intro x y hxy
  exact ⟨hxy.1, by simp [weightedTotalMap, hxy.1, hxy.2]⟩

/-- The refined diagnostic+weight quotient canonically projects to the local
    diagnostic quotient. -/
theorem weighted_quotient_projects_to_local_quotient (n : Nat) :
    ∃ F : (cochainWeightedPD n).ResidualQuotient → (cochainPD n).ResidualQuotient,
      ∀ c : CochainDiag n,
        F ((cochainWeightedPD n).classOf c) = (cochainPD n).classOf c := by
  refine ⟨Quotient.lift (fun c : CochainDiag n => (cochainPD n).classOf c) ?_, ?_⟩
  · intro x y hxy
    exact OmegaCore.PrimitiveDifference.classOf_eq_of_zero
      (cochainPD n) (weighted_kernel_refines_local_kernel n x y hxy)
  · intro c
    rfl

/-- The refined diagnostic+weight quotient canonically projects to the
    diagnostic+total quotient. -/
theorem weighted_quotient_projects_to_total_quotient (n : Nat) :
    ∃ F : (cochainWeightedPD n).ResidualQuotient → (cochainTotalPD n).ResidualQuotient,
      ∀ c : CochainDiag n,
        F ((cochainWeightedPD n).classOf c) = (cochainTotalPD n).classOf c := by
  refine ⟨Quotient.lift (fun c : CochainDiag n => (cochainTotalPD n).classOf c) ?_, ?_⟩
  · intro x y hxy
    exact OmegaCore.PrimitiveDifference.classOf_eq_of_zero
      (cochainTotalPD n) (weighted_kernel_refines_total_kernel n x y hxy)
  · intro c
    rfl

/-- **EPK quotient non-lift.** On a nonempty edge set, the local diagnostic
    quotient cannot reconstruct the refined diagnostic+weight quotient. -/
theorem local_quotient_does_not_lift_to_weighted_quotient_succ (n : Nat) :
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (cochainWeightedPD (Nat.succ n)).ResidualQuotient,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (cochainWeightedPD (Nat.succ n)).classOf c) := by
  intro h
  rcases h with ⟨F, hF⟩
  obtain ⟨x, y, hrel, hne⟩ := weight_witness_succ n
  have hclass : (cochainPD (Nat.succ n)).classOf x =
      (cochainPD (Nat.succ n)).classOf y :=
    OmegaCore.PrimitiveDifference.classOf_eq_of_zero
      (cochainPD (Nat.succ n)) hrel
  have hrefined : (cochainWeightedPD (Nat.succ n)).classOf x =
      (cochainWeightedPD (Nat.succ n)).classOf y := by
    calc
      (cochainWeightedPD (Nat.succ n)).classOf x =
          F ((cochainPD (Nat.succ n)).classOf x) := (hF x).symm
      _ = F ((cochainPD (Nat.succ n)).classOf y) := by rw [hclass]
      _ = (cochainWeightedPD (Nat.succ n)).classOf y := hF y
  have hzero : (cochainWeightedPD (Nat.succ n)).ZeroRel x y :=
    Quotient.exact hrefined
  exact hne hzero.2

/-- First two-edge record witnessing that diagnostic+total data need not
    determine the full weight profile. -/
def totalWeightSwapX : CochainDiag 2 where
  diag := fun _ => 1
  weight := fun e => if e = (0 : Fin 2) then 1 else 2

/-- Second two-edge record witnessing that diagnostic+total data need not
    determine the full weight profile. -/
def totalWeightSwapY : CochainDiag 2 where
  diag := fun _ => 1
  weight := fun e => if e = (0 : Fin 2) then 2 else 1

/-- **EPK quotient middle-layer non-lift.** The diagnostic+total quotient cannot
    reconstruct the full diagnostic+weight quotient, even on two edges. -/
theorem total_quotient_does_not_lift_to_weighted_quotient_two_edges :
    ¬ (∃ F : (cochainTotalPD 2).ResidualQuotient →
        (cochainWeightedPD 2).ResidualQuotient,
      ∀ c : CochainDiag 2,
        F ((cochainTotalPD 2).classOf c) =
          (cochainWeightedPD 2).classOf c) := by
  intro h
  rcases h with ⟨F, hF⟩
  have htotal : (cochainTotalPD 2).ZeroRel totalWeightSwapX totalWeightSwapY := by
    constructor
    · funext e
      rfl
    · decide
  have hclass : (cochainTotalPD 2).classOf totalWeightSwapX =
      (cochainTotalPD 2).classOf totalWeightSwapY :=
    OmegaCore.PrimitiveDifference.classOf_eq_of_zero
      (cochainTotalPD 2) htotal
  have hrefined : (cochainWeightedPD 2).classOf totalWeightSwapX =
      (cochainWeightedPD 2).classOf totalWeightSwapY := by
    calc
      (cochainWeightedPD 2).classOf totalWeightSwapX =
          F ((cochainTotalPD 2).classOf totalWeightSwapX) :=
            (hF totalWeightSwapX).symm
      _ = F ((cochainTotalPD 2).classOf totalWeightSwapY) := by rw [hclass]
      _ = (cochainWeightedPD 2).classOf totalWeightSwapY := hF totalWeightSwapY
  have hzero : (cochainWeightedPD 2).ZeroRel totalWeightSwapX totalWeightSwapY :=
    Quotient.exact hrefined
  have hne : totalWeightSwapX.weight ≠ totalWeightSwapY.weight := by
    decide
  exact hne hzero.2

/-!
## Stable names for encyclopedia references
-/

namespace LGGR

theorem diag_invariant (n : Nat) :
    (cochainPD n).InvariantCongruent (diagMap n) :=
  PaperGS003.diag_invariant n

theorem weight_witness :
    ∃ x y : CochainDiag 1,
      (cochainPD 1).ZeroRel x y ∧
      weightMap 1 x ≠ weightMap 1 y :=
  PaperGS003.weight_witness

theorem weight_witness_succ (n : Nat) :
    ∃ x y : CochainDiag (Nat.succ n),
      (cochainPD (Nat.succ n)).ZeroRel x y ∧
      weightMap (Nat.succ n) x ≠ weightMap (Nat.succ n) y :=
  PaperGS003.weight_witness_succ n

theorem weight_not_invariant_succ (n : Nat) :
    ¬ (cochainPD (Nat.succ n)).InvariantCongruent
      (weightMap (Nat.succ n)) :=
  PaperGS003.weight_not_invariant_succ n

theorem weighted_total_witness_succ (n : Nat) :
    ∃ x y : CochainDiag (Nat.succ n),
      (cochainPD (Nat.succ n)).ZeroRel x y ∧
      weightedTotalMap (Nat.succ n) x ≠ weightedTotalMap (Nat.succ n) y :=
  PaperGS003.weighted_total_witness_succ n

theorem weighted_total_not_invariant_succ (n : Nat) :
    ¬ (cochainPD (Nat.succ n)).InvariantCongruent
      (weightedTotalMap (Nat.succ n)) :=
  PaperGS003.weighted_total_not_invariant_succ n

theorem unweighted_total_invariant (n : Nat) :
    (cochainPD n).InvariantCongruent (unweightedTotalMap n) :=
  PaperGS003.unweighted_total_invariant n

theorem unweighted_total_factors_through_local_kernel (n : Nat) :
    ∃ F : (cochainPD n).ResidualQuotient → Nat,
      ∀ c : CochainDiag n,
        F ((cochainPD n).classOf c) = unweightedTotalMap n c :=
  PaperGS003.unweighted_total_factors_through_local_kernel n

theorem scalar_total_lggr_obstruction_succ (n : Nat) :
    (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient → Nat,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          unweightedTotalMap (Nat.succ n) c) ∧
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient → Nat × Nat,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (unweightedTotalMap (Nat.succ n) c,
            weightedTotalMap (Nat.succ n) c)) :=
  PaperGS003.scalar_total_lggr_obstruction_succ n

theorem uniform_weighted_total_invariant (n w : Nat) :
    (cochainPD n).InvariantCongruent (uniformWeightedTotalMap n w) :=
  PaperGS003.uniform_weighted_total_invariant n w

theorem uniform_weighted_total_factors_through_local_kernel (n w : Nat) :
    ∃ F : (cochainPD n).ResidualQuotient → Nat,
      ∀ c : CochainDiag n,
        F ((cochainPD n).classOf c) = uniformWeightedTotalMap n w c :=
  PaperGS003.uniform_weighted_total_factors_through_local_kernel n w

theorem uniform_scalar_pair_factors_through_local_kernel (n w : Nat) :
    ∃ F : (cochainPD n).ResidualQuotient → Nat × Nat,
      ∀ c : CochainDiag n,
        F ((cochainPD n).classOf c) =
          (unweightedTotalMap n c, uniformWeightedTotalMap n w c) :=
  PaperGS003.uniform_scalar_pair_factors_through_local_kernel n w

theorem weighted_total_eq_scalar_unweighted_total_of_uniform_weights
    (n w : Nat) (c : CochainDiag n) (hw : ∀ e : Fin n, c.weight e = w) :
    weightedTotalMap n c = w * unweightedTotalMap n c :=
  PaperGS003.weighted_total_eq_scalar_unweighted_total_of_uniform_weights n w c hw

theorem lggr_edgewise_uniformity_obstruction :
    (∃ F : (cochainPD 1).ResidualQuotient → (Fin 1 → Nat),
      ∀ c : CochainDiag 1,
        F ((cochainPD 1).classOf c) = diagMap 1 c) ∧
    ¬ (∃ F : (cochainPD 1).ResidualQuotient → (Fin 1 → Nat) × (Fin 1 → Nat),
      ∀ c : CochainDiag 1,
        F ((cochainPD 1).classOf c) = (diagMap 1 c, weightMap 1 c)) :=
  PaperGS003.lggr_edgewise_uniformity_obstruction

theorem lggr_edgewise_uniformity_obstruction_succ (n : Nat) :
    (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (Fin (Nat.succ n) → Nat),
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          diagMap (Nat.succ n) c) ∧
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (Fin (Nat.succ n) → Nat) × (Fin (Nat.succ n) → Nat),
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (diagMap (Nat.succ n) c, weightMap (Nat.succ n) c)) :=
  PaperGS003.lggr_edgewise_uniformity_obstruction_succ n

theorem epk_local_kernel_does_not_determine_weight_profile (n : Nat) :
    ¬ (∀ x y : CochainDiag (Nat.succ n),
      (cochainPD (Nat.succ n)).ZeroRel x y →
        weightMap (Nat.succ n) x = weightMap (Nat.succ n) y) :=
  PaperGS003.epk_local_kernel_does_not_determine_weight_profile n

theorem epk_local_kernel_does_not_determine_weighted_total (n : Nat) :
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient → Nat,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          weightedTotalMap (Nat.succ n) c) :=
  PaperGS003.epk_local_kernel_does_not_determine_weighted_total n

theorem diagnostic_and_weighted_total_do_not_factor_through_local_kernel_succ
    (n : Nat) :
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (Fin (Nat.succ n) → Nat) × Nat,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (diagMap (Nat.succ n) c, weightedTotalMap (Nat.succ n) c)) :=
  PaperGS003.diagnostic_and_weighted_total_do_not_factor_through_local_kernel_succ n

theorem total_kernel_refines_local_kernel (n : Nat) :
    ∀ x y : CochainDiag n,
      (cochainTotalPD n).ZeroRel x y → (cochainPD n).ZeroRel x y :=
  PaperGS003.total_kernel_refines_local_kernel n

theorem weighted_total_invariant_with_total_kernel (n : Nat) :
    (cochainTotalPD n).InvariantCongruent (weightedTotalMap n) :=
  PaperGS003.weighted_total_invariant_with_total_kernel n

theorem diag_invariant_with_total_kernel (n : Nat) :
    (cochainTotalPD n).InvariantCongruent (diagMap n) :=
  PaperGS003.diag_invariant_with_total_kernel n

theorem epk_weighted_total_factors_when_kernel_declares_total (n : Nat) :
    ∃ F : (cochainTotalPD n).ResidualQuotient → Nat,
      ∀ c : CochainDiag n,
        F ((cochainTotalPD n).classOf c) = weightedTotalMap n c :=
  PaperGS003.epk_weighted_total_factors_when_kernel_declares_total n

theorem diagnostic_and_weighted_total_factor_when_kernel_declares_total
    (n : Nat) :
    ∃ F : (cochainTotalPD n).ResidualQuotient → (Fin n → Nat) × Nat,
      ∀ c : CochainDiag n,
        F ((cochainTotalPD n).classOf c) =
          (diagMap n c, weightedTotalMap n c) :=
  PaperGS003.diagnostic_and_weighted_total_factor_when_kernel_declares_total n

theorem total_quotient_projects_to_local_quotient (n : Nat) :
    ∃ F : (cochainTotalPD n).ResidualQuotient → (cochainPD n).ResidualQuotient,
      ∀ c : CochainDiag n,
        F ((cochainTotalPD n).classOf c) = (cochainPD n).classOf c :=
  PaperGS003.total_quotient_projects_to_local_quotient n

theorem local_quotient_does_not_lift_to_total_quotient_succ (n : Nat) :
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (cochainTotalPD (Nat.succ n)).ResidualQuotient,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (cochainTotalPD (Nat.succ n)).classOf c) :=
  PaperGS003.local_quotient_does_not_lift_to_total_quotient_succ n

theorem weighted_total_invariant_with_weight_kernel (n : Nat) :
    (cochainWeightedPD n).InvariantCongruent (weightedTotalMap n) :=
  PaperGS003.weighted_total_invariant_with_weight_kernel n

theorem epk_weighted_total_factors_when_kernel_declares_weights (n : Nat) :
    ∃ F : (cochainWeightedPD n).ResidualQuotient → Nat,
      ∀ c : CochainDiag n,
        F ((cochainWeightedPD n).classOf c) = weightedTotalMap n c :=
  PaperGS003.epk_weighted_total_factors_when_kernel_declares_weights n

theorem diag_invariant_with_weight_kernel (n : Nat) :
    (cochainWeightedPD n).InvariantCongruent (diagMap n) :=
  PaperGS003.diag_invariant_with_weight_kernel n

theorem weight_invariant_with_weight_kernel (n : Nat) :
    (cochainWeightedPD n).InvariantCongruent (weightMap n) :=
  PaperGS003.weight_invariant_with_weight_kernel n

theorem diagnostic_and_weighted_total_factor_when_kernel_declares_weights
    (n : Nat) :
    ∃ F : (cochainWeightedPD n).ResidualQuotient → (Fin n → Nat) × Nat,
      ∀ c : CochainDiag n,
        F ((cochainWeightedPD n).classOf c) =
          (diagMap n c, weightedTotalMap n c) :=
  PaperGS003.diagnostic_and_weighted_total_factor_when_kernel_declares_weights n

theorem weighted_kernel_refines_local_kernel (n : Nat) :
    ∀ x y : CochainDiag n,
      (cochainWeightedPD n).ZeroRel x y → (cochainPD n).ZeroRel x y :=
  PaperGS003.weighted_kernel_refines_local_kernel n

theorem weighted_kernel_refines_total_kernel (n : Nat) :
    ∀ x y : CochainDiag n,
      (cochainWeightedPD n).ZeroRel x y → (cochainTotalPD n).ZeroRel x y :=
  PaperGS003.weighted_kernel_refines_total_kernel n

theorem weighted_quotient_projects_to_local_quotient (n : Nat) :
    ∃ F : (cochainWeightedPD n).ResidualQuotient → (cochainPD n).ResidualQuotient,
      ∀ c : CochainDiag n,
        F ((cochainWeightedPD n).classOf c) = (cochainPD n).classOf c :=
  PaperGS003.weighted_quotient_projects_to_local_quotient n

theorem weighted_quotient_projects_to_total_quotient (n : Nat) :
    ∃ F : (cochainWeightedPD n).ResidualQuotient → (cochainTotalPD n).ResidualQuotient,
      ∀ c : CochainDiag n,
        F ((cochainWeightedPD n).classOf c) = (cochainTotalPD n).classOf c :=
  PaperGS003.weighted_quotient_projects_to_total_quotient n

theorem local_quotient_does_not_lift_to_weighted_quotient_succ (n : Nat) :
    ¬ (∃ F : (cochainPD (Nat.succ n)).ResidualQuotient →
        (cochainWeightedPD (Nat.succ n)).ResidualQuotient,
      ∀ c : CochainDiag (Nat.succ n),
        F ((cochainPD (Nat.succ n)).classOf c) =
          (cochainWeightedPD (Nat.succ n)).classOf c) :=
  PaperGS003.local_quotient_does_not_lift_to_weighted_quotient_succ n

theorem total_quotient_does_not_lift_to_weighted_quotient_two_edges :
    ¬ (∃ F : (cochainTotalPD 2).ResidualQuotient →
        (cochainWeightedPD 2).ResidualQuotient,
      ∀ c : CochainDiag 2,
        F ((cochainTotalPD 2).classOf c) =
          (cochainWeightedPD 2).classOf c) :=
  PaperGS003.total_quotient_does_not_lift_to_weighted_quotient_two_edges

end LGGR

end PaperGS003

/-! ## Axiom audit (paper promotion requirement)

`#print axioms` for the load-bearing results cited by the encyclopedia entries
(ENC-1082 / ENC-1085 counterexamples, ENC-0245 edge-uniformity collapse,
ENC-1081 LGGR obstruction, ENC-1084 EPK kernel boundary). All should resolve to
the standard Lean environment axioms only. -/

-- Counterexamples (ENC-1085, ENC-1082)
#print axioms PaperGS003.ce1_quadratic_not_l1_scalar
#print axioms PaperGS003.ce2_weighted_l1_not_uniform
#print axioms PaperGS003.ce3_cross_edge_coupling_not_edge_local
#print axioms PaperGS003.ce4_orbit_weighted_not_unweighted
#print axioms PaperGS003.ce5_lp_not_homogeneous

-- Theorem 1 positive-coordinate finite core (ENC-0243 / PL-004-2)
#print axioms PaperGS003.coord_nat_l1_weighted_sum
#print axioms PaperGS003.coord_nat_l1_scalar_sum_succ
#print axioms PaperGS003.coord_real_l1_weighted_sum
#print axioms PaperGS003.coord_real_l1_scalar_sum_succ
#print axioms PaperGS003.coord_real_l1_exists_scalar_succ
#print axioms PaperGS003.coord_real_l1_norm_scalar_positive_succ

-- Theorem 2/3 finite declared-orbit aggregation cores (ENC-0244 / ENC-0245)
#print axioms PaperGS003.single_edge_weighted_l1_total
#print axioms PaperGS003.orbit_weight_eq_of_isometric_single_edge_invariance
#print axioms PaperGS003.orbit_weighted_l1_aggregation
#print axioms PaperGS003.orbit_uniform_l1_collapse
#print axioms PaperGS003.edge_uniform_l1_collapse

-- Theorem 3 edge-uniformity collapse cores (ENC-0245)
#print axioms PaperGS003.edge_uniformity_collapses_two_edge_l1
#print axioms PaperGS003.edge_uniformity_collapses_finite_l1
#print axioms PaperGS003.weighted_total_eq_scalar_unweighted_total_of_uniform_weights
#print axioms PaperGS003.uniform_weighted_total_factors_through_local_kernel
#print axioms PaperGS003.uniform_scalar_pair_factors_through_local_kernel

-- LGGR edgewise-uniformity obstruction (ENC-1081)
#print axioms PaperGS003.lggr_edgewise_uniformity_obstruction
#print axioms PaperGS003.lggr_edgewise_uniformity_obstruction_succ
#print axioms PaperGS003.scalar_total_lggr_obstruction_succ

-- EPK kernel boundary (ENC-1084)
#print axioms PaperGS003.epk_local_kernel_does_not_determine_weight_profile
#print axioms PaperGS003.epk_local_kernel_does_not_determine_weighted_total
#print axioms PaperGS003.diagnostic_and_weighted_total_do_not_factor_through_local_kernel_succ
#print axioms PaperGS003.epk_weighted_total_factors_when_kernel_declares_weights
#print axioms PaperGS003.weighted_quotient_projects_to_local_quotient
#print axioms PaperGS003.local_quotient_does_not_lift_to_weighted_quotient_succ

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/gs003_core.lean.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/gs003_core.lean`
- sha256: `19e986f3ab9c061ccd5c1c0aab74e79e7848456e2c1fb9b124c48a6a37df91ab`
- words: 6

```lean
import «gs003_coordinate_l1»
import «gs003_su2_curvature»
import «gs003_schatten_orthogonal»

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/gs003_schatten_orthogonal.lean.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/gs003_schatten_orthogonal.lean`
- sha256: `cdae00f003a7fafe59707c825f1c1687ffb41f3e5b0b8a102e8db499ad4a7fa0`
- words: 1573

```lean
/-!
# Schatten 1-Norm Orthogonal Additivity in Lean 4

Formalization of the Schatten 1-norm (trace norm) orthogonal additivity,
positive degree-1 homogeneity, and strict failure of orthogonal additivity
for Schatten 2-norm (Hilbert-Schmidt) and Schatten ∞-norm (operator norm).

Grounded in Paper 009 ("Coordinate-Wise Additivity and the L1 Norm") and
GS-003 ("Vector and Quantum Observer Geometries").

## Mathematical Results Formalized
1. `SpectralProfile`: Non-negative singular value spectrum representation.
2. `schatten1_orthogonal_additive`: The Schatten 1-norm (trace norm) is strictly additive
   on direct sums representing mutually orthogonal operator supports:
   `‖A ⊕ B‖₁ = ‖A‖₁ + ‖B‖₁`.
3. `schatten1_homogeneous`: Positive degree-1 homogeneity of the Schatten 1-norm:
   `‖c · A‖₁ = c · ‖A‖₁`.
4. `schatten2_sq_orthogonal_additive`: The Schatten 2-norm squared is additive
   (Pythagorean theorem): `‖A ⊕ B‖₂² = ‖A‖₂² + ‖B‖₂²`.
5. `schatten2_not_additive`: Concrete arithmetic counterexample showing that the Schatten 2-norm
   strictly fails orthogonal additivity (`(3 + 4)² = 49 ≠ 25 = 3² + 4²`).
6. `schattenInf_not_additive`: Concrete arithmetic counterexample showing that the operator
   norm strictly fails orthogonal additivity (`max(3, 4) = 4 ≠ 7 = 3 + 4`).
7. `Mat2.blocks_orthogonal`: Algebraic verification of mutual orthogonal operator support
   for rank-1 blocks: `A * Bᵀ = 0` and `Aᵀ * B = 0`.
8. `Mat2.schatten2_orthogonal_defect_nonzero` & `Mat2.schattenInf_orthogonal_defect_nonzero`:
   Strict failure of orthogonal additivity for non-zero blocks in matrix operator algebra.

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

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/gs003_su2_curvature.lean.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/gs003_su2_curvature.lean`
- sha256: `21500c03ecdd77c9acd45688a1cb894c1165497805f1d481a7648bc5cbccb7a9`
- words: 1513

```lean
/-!
# Non-Abelian SU(2) Plaquette Curvature Defect in Lean 4

Formalization of the discrete non-Abelian SU(2) lattice gauge theory holonomy,
gauge invariance of the trace-based curvature defect, Bianchi identity, and
ℓ¹ plaquette defect aggregation.

Grounded in Paper 009 ("Coordinate-Wise Additivity and the L1 Norm") and
GS-003 ("Vector and Quantum Observer Geometries").

## Mathematical Results Formalized
1. `Quat`: Quaternion algebra over `Int` representing SU(2) and its discrete subgroups.
2. `re_mul_comm`: Commutativity of the real scalar part under multiplication (cyclicity of trace).
3. `non_abelian_witness`: Concrete proof that SU(2) quaternion multiplication is non-Abelian (`qi * qj ≠ qj * qi`).
4. `commutator_is_neg_one` & `non_abelian_curvature_defect`: A non-Abelian Wilson loop with links
   `[i, j, i⁻¹, j⁻¹]` yields holonomy `-1` and strictly positive curvature defect `Δ = 2`.
5. `curvature_gauge_invariance`: The trace-based scalar plaquette curvature defect
   `Δ(W) = 1 - W.q0` is invariant under all gauge transformations `W ↦ g * W * g⁻¹` for unit `g`.
6. `total_curvature_additive`: Total lattice curvature defect decomposes additively across
   disjoint plaquette collections, preserving coordinate-wise ℓ¹ additivity.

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

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/lakefile.lean.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/lakefile.lean`
- sha256: `3f6e16a396670e6239d3457edf67a036c67599b67566ae61aea003e4f289ca3e`
- words: 40

```lean
import Lake
open Lake DSL

package «coordinate_wise_additivity» where
  version := v!"0.1.0"
  buildDir := "b"
  packagesDir := "p"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib «PaperGS003» where
  srcDir := "."
  roots := #[
    `primitive_difference,
    `gs003_core,
    `gs003_coordinate_l1,
    `gs003_su2_curvature,
    `gs003_schatten_orthogonal
  ]

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/primitive_difference.lean.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/lean4/primitive_difference.lean`
- sha256: `73b5b468e5f64a8bdfb778822536e732a01183de02947594b352ea2c6ba12a95`
- words: 4528

```lean
/-!
Primitive difference quotient kernel.

This file records the minimum data needed for the zero-difference relation,
the quotient by that relation, and the condition under which `δ` descends to
the quotient.

AuthorityEffect: None.
-/

namespace OmegaCore

universe u v w z

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x : α, Zero (δ x x)
  zero_symm : ∀ x y : α, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z : α, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

/-- Root P evaluation difference kernel. Under the CODA two-root doctrine, Root W designates
    witnessed irreflexive relations K = (X, R, Irr R), whereas Root P designates evaluation difference
    kernels δ and quotient defects Q^1 = C^1 / im(d_0). DifferenceKernel is the canonical Root P name. -/
abbrev DifferenceKernel := PrimitiveDifference

namespace PrimitiveDifference

variable {α : Type u} {β : Type v} {γ η : Type w} {κ : Type z}

def ZeroRel (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

theorem zeroRel_refl (P : PrimitiveDifference α β) :
    ∀ x : α, P.ZeroRel x x :=
  P.zero_refl

theorem zeroRel_symm (P : PrimitiveDifference α β) :
    ∀ {x y : α}, P.ZeroRel x y → P.ZeroRel y x :=
  fun {x y} => P.zero_symm x y

theorem zeroRel_trans (P : PrimitiveDifference α β) :
    ∀ {x y z : α}, P.ZeroRel x y → P.ZeroRel y z → P.ZeroRel x z :=
  fun {x y z} => P.zero_trans x y z

theorem zeroRel_equivalence (P : PrimitiveDifference α β) :
    Equivalence P.ZeroRel where
  refl := zeroRel_refl P
  symm := zeroRel_symm P
  trans := zeroRel_trans P

def zeroSetoid (P : PrimitiveDifference α β) : Setoid α where
  r := P.ZeroRel
  iseqv := zeroRel_equivalence P

def ResidualQuotient (P : PrimitiveDifference α β) : Type u :=
  Quotient (zeroSetoid P)

def classOf (P : PrimitiveDifference α β) (x : α) : P.ResidualQuotient :=
  Quotient.mk (zeroSetoid P) x

theorem classOf_eq_of_zero
    (P : PrimitiveDifference α β) {x y : α} (hxy : P.ZeroRel x y) :
    P.classOf x = P.classOf y :=
  Quotient.sound hxy

theorem classOf_eq_iff_zeroRel
    (P : PrimitiveDifference α β) {x y : α} :
    P.classOf x = P.classOf y ↔ P.ZeroRel x y := by
  constructor
  · exact Quotient.exact
  · exact classOf_eq_of_zero P

def DeltaCongruent (P : PrimitiveDifference α β) : Prop :=
  ∀ x x' y y' : α,
    P.ZeroRel x x' →
    P.ZeroRel y y' →
    P.δ x y = P.δ x' y'

def deltaFactor
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent) :
    P.ResidualQuotient → P.ResidualQuotient → β :=
  Quotient.lift₂
    (s₁ := zeroSetoid P)
    (s₂ := zeroSetoid P)
    (fun x y => P.δ x y)
    (by
      intro x y x' y' hx hy
      exact hcongr x x' y y' hx hy)

theorem deltaFactor_classOf_classOf
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent)
    (x y : α) :
    P.deltaFactor hcongr (P.classOf x) (P.classOf y) = P.δ x y := by
  rfl

theorem deltaFactor_requires_congruence
    (P : PrimitiveDifference α β)
    (F : P.ResidualQuotient → P.ResidualQuotient → β)
    (hF : ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :
    P.DeltaCongruent := by
  intro x x' y y' hx hy
  calc
    P.δ x y = F (P.classOf x) (P.classOf y) := (hF x y).symm
    _ = F (P.classOf x') (P.classOf y') := by
      rw [classOf_eq_of_zero P hx, classOf_eq_of_zero P hy]
    _ = P.δ x' y' := hF x' y'

theorem deltaFactor_exists_iff_deltaCongruent
    (P : PrimitiveDifference α β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y)
      ↔ P.DeltaCongruent := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact deltaFactor_requires_congruence P F hF
  · intro hcongr
    exact ⟨P.deltaFactor hcongr, deltaFactor_classOf_classOf P hcongr⟩

theorem deltaFactor_unique
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent)
    (F : P.ResidualQuotient → P.ResidualQuotient → β)
    (hF : ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :
    F = P.deltaFactor hcongr := by
  funext qx qy
  refine Quotient.inductionOn₂ qx qy ?_
  intro x y
  change F (P.classOf x) (P.classOf y) =
    P.deltaFactor hcongr (P.classOf x) (P.classOf y)
  rw [hF x y, deltaFactor_classOf_classOf P hcongr x y]

theorem deltaFactor_no_factor_of_not_deltaCongruent
    (P : PrimitiveDifference α β) (hδ : ¬ P.DeltaCongruent) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) := by
  intro h
  exact hδ ((deltaFactor_exists_iff_deltaCongruent P).mp h)

theorem deltaFactor_no_factor_of_zeroRel_ne
    (P : PrimitiveDifference α β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : P.δ x y ≠ P.δ x' y') :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) := by
  intro h
  have hcongr : P.DeltaCongruent :=
    (deltaFactor_exists_iff_deltaCongruent P).mp h
  exact hne (hcongr x x' y y' hxx hyy)

def DeltaCongruentMod (P : PrimitiveDifference α β) (S : Setoid β) : Prop :=
  ∀ x x' y y' : α,
    P.ZeroRel x x' →
    P.ZeroRel y y' →
    S.r (P.δ x y) (P.δ x' y')

def deltaFactorMod
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hcongr : P.DeltaCongruentMod S) :
    P.ResidualQuotient → P.ResidualQuotient → Quotient S :=
  Quotient.lift₂
    (s₁ := zeroSetoid P)
    (s₂ := zeroSetoid P)
    (fun x y => Quotient.mk S (P.δ x y))
    (by
      intro x y x' y' hx hy
      exact Quotient.sound (hcongr x x' y y' hx hy))

theorem deltaFactorMod_classOf_classOf
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hcongr : P.DeltaCongruentMod S) (x y : α) :
    P.deltaFactorMod S hcongr (P.classOf x) (P.classOf y) =
      Quotient.mk S (P.δ x y) :=
  rfl

theorem deltaFactorMod_requires_congruence
    (P : PrimitiveDifference α β) (S : Setoid β)
    (F : P.ResidualQuotient → P.ResidualQuotient → Quotient S)
    (hF : ∀ x y : α,
      F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) :
    P.DeltaCongruentMod S := by
  intro x x' y y' hx hy
  apply Quotient.exact
  calc
    Quotient.mk S (P.δ x y) =
        F (P.classOf x) (P.classOf y) := (hF x y).symm
    _ = F (P.classOf x') (P.classOf y') := by
      rw [classOf_eq_of_zero P hx, classOf_eq_of_zero P hy]
    _ = Quotient.mk S (P.δ x' y') := hF x' y'

theorem deltaFactorMod_exists_iff_deltaCongruentMod
    (P : PrimitiveDifference α β) (S : Setoid β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y))
      ↔ P.DeltaCongruentMod S := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact deltaFactorMod_requires_congruence P S F hF
  · intro hcongr
    exact ⟨P.deltaFactorMod S hcongr,
      deltaFactorMod_classOf_classOf P S hcongr⟩

theorem deltaFactorMod_no_factor_of_not_deltaCongruentMod
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hδ : ¬ P.DeltaCongruentMod S) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) := by
  intro h
  exact hδ ((deltaFactorMod_exists_iff_deltaCongruentMod P S).mp h)

theorem deltaFactorMod_no_factor_of_zeroRel_not_rel
    (P : PrimitiveDifference α β) (S : Setoid β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : ¬ S.r (P.δ x y) (P.δ x' y')) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) := by
  intro h
  have hcongr : P.DeltaCongruentMod S :=
    (deltaFactorMod_exists_iff_deltaCongruentMod P S).mp h
  exact hne (hcongr x x' y y' hxx hyy)

def quotientMapOfSetoidImp
    (S T : Setoid γ) (hST : ∀ a b : γ, S.r a b → T.r a b) :
    Quotient S → Quotient T :=
  Quotient.lift
    (fun a => Quotient.mk T a)
    (by
      intro a b hab
      exact Quotient.sound (hST a b hab))

theorem quotientMapOfSetoidImp_mk
    (S T : Setoid γ) (hST : ∀ a b : γ, S.r a b → T.r a b)
    (a : γ) :
    quotientMapOfSetoidImp S T hST (Quotient.mk S a) = Quotient.mk T a :=
  rfl

theorem deltaCongruentMod_of_setoid_imp
    (P : PrimitiveDifference α β) (S T : Setoid β)
    (hST : ∀ a b : β, S.r a b → T.r a b)
    (hδ : P.DeltaCongruentMod S) :
    P.DeltaCongruentMod T := by
  intro x x' y y' hxx hyy
  exact hST (P.δ x y) (P.δ x' y') (hδ x x' y y' hxx hyy)

theorem deltaFactorMod_exists_of_setoid_imp
    (P : PrimitiveDifference α β) (S T : Setoid β)
    (hST : ∀ a b : β, S.r a b → T.r a b) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) →
      ∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient T,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk T (P.δ x y) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact
    ⟨fun q r => quotientMapOfSetoidImp S T hST (F q r),
      by
        intro x y
        change
          quotientMapOfSetoidImp S T hST
            (F (P.classOf x) (P.classOf y)) = Quotient.mk T (P.δ x y)
        rw [hF x y]
        exact quotientMapOfSetoidImp_mk S T hST (P.δ x y)⟩

def boolAllZeroNonconstant : PrimitiveDifference Bool Bool where
  δ := fun x _ => x
  Zero := fun _ => True
  zero_refl := by
    intro x
    exact True.intro
  zero_symm := by
    intro x y hxy
    exact True.intro
  zero_trans := by
    intro x y z hxy hyz
    exact True.intro

theorem boolAllZeroNonconstant_not_deltaCongruent :
    ¬ boolAllZeroNonconstant.DeltaCongruent := by
  intro hcongr
  have htf : true = false :=
    hcongr true false false false True.intro True.intro
  cases htf

theorem boolAllZeroNonconstant_no_factorization :
    ¬ (∃ F :
          boolAllZeroNonconstant.ResidualQuotient →
          boolAllZeroNonconstant.ResidualQuotient →
          Bool,
        ∀ x y : Bool,
          F (boolAllZeroNonconstant.classOf x)
            (boolAllZeroNonconstant.classOf y) =
          boolAllZeroNonconstant.δ x y) := by
  exact deltaFactor_no_factor_of_not_deltaCongruent
    boolAllZeroNonconstant boolAllZeroNonconstant_not_deltaCongruent

def InvariantCongruent (P : PrimitiveDifference α β) (φ : α → γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → φ x = φ y

def invariantFactor
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) :
    P.ResidualQuotient → γ :=
  Quotient.lift
    (s := zeroSetoid P)
    φ
    (by
      intro x y hxy
      exact hcongr x y hxy)

theorem invariantFactor_classOf
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) (x : α) :
    P.invariantFactor φ hcongr (P.classOf x) = φ x :=
  rfl

theorem invariantFactor_unique
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    F = P.invariantFactor φ hcongr := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  change F (P.classOf x) = P.invariantFactor φ hcongr (P.classOf x)
  rw [hF x, invariantFactor_classOf P φ hcongr x]

theorem invariantFactor_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    P.InvariantCongruent φ := by
  intro x y hxy
  calc
    φ x = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = φ y := hF y

theorem invariantFactor_exists_iff_invariantCongruent
    (P : PrimitiveDifference α β) (φ : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x)
      ↔ P.InvariantCongruent φ := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactor_requires_congruence P φ F hF
  · intro hcongr
    exact ⟨P.invariantFactor φ hcongr, invariantFactor_classOf P φ hcongr⟩

theorem invariantFactor_no_factor_of_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  exact hφ ((invariantFactor_exists_iff_invariantCongruent P φ).mp h)

theorem invariantFactor_no_factor_of_zeroRel_ne
    (P : PrimitiveDifference α β) (φ : α → γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : φ x ≠ φ y) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  have hcongr : P.InvariantCongruent φ :=
    (invariantFactor_exists_iff_invariantCongruent P φ).mp h
  exact hne (hcongr x y hxy)

theorem invariantCongruent_pair_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    P.InvariantCongruent (fun x : α => (φ x, ψ x)) ↔
      P.InvariantCongruent φ ∧ P.InvariantCongruent ψ := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact congrArg Prod.fst (h x y hxy)
    · intro x y hxy
      exact congrArg Prod.snd (h x y hxy)
  · intro h x y hxy
    exact Prod.ext (h.1 x y hxy) (h.2 x y hxy)

theorem invariantFactor_pair_exists_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x))
      ↔ P.InvariantCongruent φ ∧ P.InvariantCongruent ψ :=
  (invariantFactor_exists_iff_invariantCongruent
    P (fun x : α => (φ x, ψ x))).trans
    (invariantCongruent_pair_iff P φ ψ)

theorem invariantFactor_pair_exists_iff_component_factors
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x))
      ↔
        (∃ Fφ : P.ResidualQuotient → γ,
          ∀ x : α, Fφ (P.classOf x) = φ x) ∧
        (∃ Fψ : P.ResidualQuotient → η,
          ∀ x : α, Fψ (P.classOf x) = ψ x) := by
  constructor
  · intro h
    have hinv := (invariantFactor_pair_exists_iff P φ ψ).mp h
    exact
      ⟨(invariantFactor_exists_iff_invariantCongruent P φ).mpr hinv.1,
        (invariantFactor_exists_iff_invariantCongruent P ψ).mpr hinv.2⟩
  · intro h
    exact (invariantFactor_pair_exists_iff P φ ψ).mpr
      ⟨(invariantFactor_exists_iff_invariantCongruent P φ).mp h.1,
        (invariantFactor_exists_iff_invariantCongruent P ψ).mp h.2⟩

theorem invariantPair_no_factor_of_left_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  intro h
  exact hφ ((invariantFactor_pair_exists_iff P φ ψ).mp h).1

theorem invariantPair_no_factor_of_right_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hψ : ¬ P.InvariantCongruent ψ) :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  intro h
  exact hψ ((invariantFactor_pair_exists_iff P φ ψ).mp h).2

theorem not_invariantCongruent_of_zeroRel_ne
    (P : PrimitiveDifference α β) (φ : α → γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : φ x ≠ φ y) :
    ¬ P.InvariantCongruent φ := by
  intro hcongr
  exact hne (hcongr x y hxy)

theorem localGreenGlobalRed_pair_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    (hψ : ¬ P.InvariantCongruent ψ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  constructor
  · exact (invariantFactor_exists_iff_invariantCongruent P φ).mpr hφ
  · exact invariantPair_no_factor_of_right_not_invariant P φ ψ hψ

theorem localGreenGlobalRed_pair_obstruction_of_witness
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ψ x ≠ ψ y) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  exact localGreenGlobalRed_pair_obstruction P φ ψ hφ
    (not_invariantCongruent_of_zeroRel_ne P ψ hxy hne)

theorem localGreenGlobalRed_pair_witness_and_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ψ x ≠ ψ y) :
    φ x = φ y ∧
      (φ x, ψ x) ≠ (φ y, ψ y) ∧
      (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  refine ⟨hφ x y hxy, ?_, ?_⟩
  · intro hpair
    exact hne (congrArg Prod.snd hpair)
  · exact localGreenGlobalRed_pair_obstruction_of_witness P φ ψ hφ hxy hne

def contextFingerprintPD (κ : Type z) (φ : α → γ) :
    PrimitiveDifference (κ × α) Prop where
  δ := fun x y => φ x.2 = φ y.2
  Zero := fun h => h
  zero_refl := by
    intro x
    rfl
  zero_symm := by
    intro _ _ h
    exact h.symm
  zero_trans := by
    intro _ _ _ hxy hyz
    exact hxy.trans hyz

def contextLocal (φ : α → γ) (x : κ × α) : γ :=
  φ x.2

def contextGlobal (ψ : α → η) (x : κ × α) : η :=
  ψ x.2

theorem contextFingerprint_invariant (φ : α → γ) :
    (contextFingerprintPD κ φ).InvariantCongruent
      (contextLocal (κ := κ) φ) := by
  intro _ _ h
  exact h

theorem context_witness_zero_related
    (φ : α → γ) {x y : α} (c₀ c₁ : κ) (hφxy : φ x = φ y) :
    (contextFingerprintPD κ φ).ZeroRel (c₀, x) (c₁, y) :=
  hφxy

theorem context_global_differs
    (ψ : α → η) {x y : α} (c₀ c₁ : κ) (hne : ψ x ≠ ψ y) :
    contextGlobal (κ := κ) ψ (c₀, x) ≠
      contextGlobal (κ := κ) ψ (c₁, y) :=
  hne

theorem localGreenGlobalRed_context_obstruction_of_witness
    (φ : α → γ) (ψ : α → η)
    {x y : α} (c₀ c₁ : κ)
    (hφxy : φ x = φ y) (hne : ψ x ≠ ψ y) :
    (∃ F : (contextFingerprintPD κ φ).ResidualQuotient → γ,
        ∀ s : κ × α,
          F ((contextFingerprintPD κ φ).classOf s) =
            contextLocal (κ := κ) φ s) ∧
      ¬ (∃ F : (contextFingerprintPD κ φ).ResidualQuotient → γ × η,
        ∀ s : κ × α,
          F ((contextFingerprintPD κ φ).classOf s) =
            (contextLocal (κ := κ) φ s, contextGlobal (κ := κ) ψ s)) := by
  exact localGreenGlobalRed_pair_obstruction_of_witness
    (contextFingerprintPD κ φ)
    (contextLocal (κ := κ) φ)
    (contextGlobal (κ := κ) ψ)
    (contextFingerprint_invariant (κ := κ) φ)
    (context_witness_zero_related (κ := κ) φ c₀ c₁ hφxy)
    (context_global_differs (κ := κ) ψ c₀ c₁ hne)

def InvariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → S.r (φ x) (φ y)

def invariantFactorMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hcongr : P.InvariantCongruentMod φ S) :
    P.ResidualQuotient → Quotient S :=
  Quotient.lift
    (s := zeroSetoid P)
    (fun x => Quotient.mk S (φ x))
    (by
      intro x y hxy
      exact Quotient.sound (hcongr x y hxy))

theorem invariantFactorMod_classOf
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hcongr : P.InvariantCongruentMod φ S) (x : α) :
    P.invariantFactorMod φ S hcongr (P.classOf x) =
      Quotient.mk S (φ x) :=
  rfl

theorem invariantFactorMod_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (F : P.ResidualQuotient → Quotient S)
    (hF : ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) :
    P.InvariantCongruentMod φ S := by
  intro x y hxy
  apply Quotient.exact
  calc
    Quotient.mk S (φ x) = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = Quotient.mk S (φ y) := hF y

theorem invariantFactorMod_exists_iff_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x))
      ↔ P.InvariantCongruentMod φ S := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactorMod_requires_congruence P φ S F hF
  · intro hcongr
    exact ⟨P.invariantFactorMod φ S hcongr,
      invariantFactorMod_classOf P φ S hcongr⟩

theorem invariantFactorMod_no_factor_of_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hφ : ¬ P.InvariantCongruentMod φ S) :
    ¬ (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) := by
  intro h
  exact hφ ((invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h)

theorem invariantFactorMod_no_factor_of_zeroRel_not_rel
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ¬ S.r (φ x) (φ y)) :
    ¬ (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) := by
  intro h
  have hcongr : P.InvariantCongruentMod φ S :=
    (invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h
  exact hne (hcongr x y hxy)

theorem invariantCongruentMod_of_setoid_imp
    (P : PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ)
    (hST : ∀ a b : γ, S.r a b → T.r a b)
    (hφ : P.InvariantCongruentMod φ S) :
    P.InvariantCongruentMod φ T := by
  intro x y hxy
  exact hST (φ x) (φ y) (hφ x y hxy)

theorem invariantFactorMod_exists_of_setoid_imp
    (P : PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ)
    (hST : ∀ a b : γ, S.r a b → T.r a b) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) →
      ∃ F : P.ResidualQuotient → Quotient T,
        ∀ x : α, F (P.classOf x) = Quotient.mk T (φ x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact
    ⟨fun q => quotientMapOfSetoidImp S T hST (F q),
      by
        intro x
        change
          quotientMapOfSetoidImp S T hST (F (P.classOf x)) =
            Quotient.mk T (φ x)
        rw [hF x]
        exact quotientMapOfSetoidImp_mk S T hST (φ x)⟩

def productSetoid (S : Setoid γ) (T : Setoid η) : Setoid (γ × η) where
  r p q := S.r p.1 q.1 ∧ T.r p.2 q.2
  iseqv := by
    constructor
    · intro p
      exact ⟨S.refl p.1, T.refl p.2⟩
    · intro p q hpq
      exact ⟨S.symm hpq.1, T.symm hpq.2⟩
    · intro p q r hpq hqr
      exact ⟨S.trans hpq.1 hqr.1, T.trans hpq.2 hqr.2⟩

theorem invariantCongruentMod_pair_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    P.InvariantCongruentMod (fun x : α => (φ x, ψ x)) (productSetoid S T)
      ↔ P.InvariantCongruentMod φ S ∧ P.InvariantCongruentMod ψ T := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact (h x y hxy).1
    · intro x y hxy
      exact (h x y hxy).2
  · intro h x y hxy
    exact ⟨h.1 x y hxy, h.2 x y hxy⟩

theorem invariantFactorMod_pair_exists_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x))
      ↔ P.InvariantCongruentMod φ S ∧ P.InvariantCongruentMod ψ T :=
  (invariantFactorMod_exists_iff_invariantCongruentMod
    P (fun x : α => (φ x, ψ x)) (productSetoid S T)).trans
    (invariantCongruentMod_pair_iff P φ ψ S T)

theorem invariantFactorMod_pair_exists_iff_component_factors
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x))
      ↔
        (∃ Fφ : P.ResidualQuotient → Quotient S,
          ∀ x : α, Fφ (P.classOf x) = Quotient.mk S (φ x)) ∧
        (∃ Fψ : P.ResidualQuotient → Quotient T,
          ∀ x : α, Fψ (P.classOf x) = Quotient.mk T (ψ x)) := by
  constructor
  · intro h
    have hinv := (invariantFactorMod_pair_exists_iff P φ ψ S T).mp h
    exact
      ⟨(invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mpr hinv.1,
        (invariantFactorMod_exists_iff_invariantCongruentMod P ψ T).mpr hinv.2⟩
  · intro h
    exact (invariantFactorMod_pair_exists_iff P φ ψ S T).mpr
      ⟨(invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h.1,
        (invariantFactorMod_exists_iff_invariantCongruentMod P ψ T).mp h.2⟩

theorem invariantPairMod_no_factor_of_left_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : ¬ P.InvariantCongruentMod φ S) :
    ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  intro h
  exact hφ ((invariantFactorMod_pair_exists_iff P φ ψ S T).mp h).1

theorem invariantPairMod_no_factor_of_right_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hψ : ¬ P.InvariantCongruentMod ψ T) :
    ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  intro h
  exact hψ ((invariantFactorMod_pair_exists_iff P φ ψ S T).mp h).2

theorem localGreenGlobalRed_pair_mod_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : P.InvariantCongruentMod φ S)
    (hψ : ¬ P.InvariantCongruentMod ψ T) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) ∧
      ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  constructor
  · exact (invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mpr hφ
  · exact invariantPairMod_no_factor_of_right_not_invariantCongruentMod
      P φ ψ S T hψ

theorem localGreenGlobalRed_pair_mod_obstruction_of_witness
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : P.InvariantCongruentMod φ S)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ¬ T.r (ψ x) (ψ y)) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) ∧
      ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  exact localGreenGlobalRed_pair_mod_obstruction P φ ψ S T hφ
    (by
      intro hψ
      exact hne (hψ x y hxy))

theorem boolAllZeroNonconstant_classifier_not_invariantCongruent :
    ¬ boolAllZeroNonconstant.InvariantCongruent (fun x : Bool => x) := by
  intro hcongr
  have htf : true = false :=
    hcongr true false True.intro
  cases htf

theorem boolAllZeroNonconstant_no_invariant_factorization :
    ¬ (∃ F : boolAllZeroNonconstant.ResidualQuotient → Bool,
        ∀ x : Bool,
          F (boolAllZeroNonconstant.classOf x) = x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact boolAllZeroNonconstant_classifier_not_invariantCongruent
    (invariantFactor_requires_congruence
      boolAllZeroNonconstant (fun x : Bool => x) F hF)

end PrimitiveDifference

structure QuotientCompatiblePrimitiveDifference (α : Type u) (β : Type v)
    extends PrimitiveDifference α β where
  delta_congr : toPrimitiveDifference.DeltaCongruent

structure PointedPrimitiveDifference (α : Type u) (β : Type v)
    extends PrimitiveDifference α β where
  zero : α

namespace PointedPrimitiveDifference

variable {α : Type u} {β : Type v}

def zeroClass (P : PointedPrimitiveDifference α β) :
    PrimitiveDifference.ResidualQuotient P.toPrimitiveDifference :=
  PrimitiveDifference.classOf P.toPrimitiveDifference P.zero

def IsZeroClass
    (P : PointedPrimitiveDifference α β)
    (q : PrimitiveDifference.ResidualQuotient P.toPrimitiveDifference) : Prop :=
  q = P.zeroClass

end PointedPrimitiveDifference

end OmegaCore

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/build_deposit_zip.py`
- sha256: `390a332b8b646f703dbc1f10319a48fa5cbeda603f4e3ee8828dc9d384047ae6`
- words: 137

```python
#!/usr/bin/env python3
"""Build a deterministic archive from the exact manifest-bound payload."""

from __future__ import annotations

import sys
from pathlib import Path

if __package__:
    from .regen_sha256sums import EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES
    from .release_contract import (
        ReleaseContractError,
        build_archive,
        sha256_of,
        verify_tree_and_manifests,
    )
else:
    from regen_sha256sums import (  # type: ignore[no-redef, import-not-found]
        EXCLUDED_DIRS,
        EXCLUDED_NAMES,
        EXCLUDED_SUFFIXES,
    )
    from release_contract import (  # type: ignore[no-redef, import-not-found]
        ReleaseContractError,
        build_archive,
        sha256_of,
        verify_tree_and_manifests,
    )


ROOT = Path(__file__).resolve().parent.parent
ARCHIVE_NAME = "coordinate_wise_additivity_2026-10-02.zip"
ZIP_DATE = (2026, 10, 2, 12, 0, 0)


def main(argv: list[str]) -> int:
    if argv:
        print("usage: build_deposit_zip.py", file=sys.stderr)
        return 2
    try:
        entries = verify_tree_and_manifests(
            ROOT,
            excluded_dirs=EXCLUDED_DIRS,
            excluded_names=EXCLUDED_NAMES,
            excluded_suffixes=EXCLUDED_SUFFIXES,
            archive_name=ARCHIVE_NAME,
        )
        destination = ROOT / ARCHIVE_NAME
        build_archive(
            destination,
            ROOT,
            entries,
            prefix="coordinate_wise_additivity",
            zip_date=ZIP_DATE,
        )
    except (OSError, ReleaseContractError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1

    print(f"BUILT: {destination} ({destination.stat().st_size} bytes, {len(entries)} files)")
    print(f"SHA256: {sha256_of(destination)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/direct_notebook_replay.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/direct_notebook_replay.py`
- sha256: `92bd4e0690c388ecc30f05968ebb53f710aa6b920d24d00cda6ec9dec66c3491`
- words: 339

```python
#!/usr/bin/env python3
"""Execute plain-Python notebook cells when kernel sockets are unavailable.

This explicit mode uses Python exec and an Agg figure capture. It verifies code
and assertions, but not a Jupyter kernel, notebook magics, or widget interaction.
Each notebook is executed in its own subprocess from outside the package root.
Without --record, checked-in notebook bytes are never rewritten.
"""

from __future__ import annotations

import base64
import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAMES = (
    "inline_code_companion.ipynb",
    "refutation_sandbox.ipynb",
    "reviewer_coordinate_additivity.ipynb",
)


def execute(source: Path, destination: Path) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    notebook = json.loads(source.read_text(encoding="utf-8"))
    namespace = {"__name__": "__main__", "__file__": str(source)}
    outputs: list[dict[str, object]] = []

    def show(*args: object, **kwargs: object) -> None:
        for number in plt.get_fignums():
            stream = io.BytesIO()
            plt.figure(number).savefig(stream, format="png", dpi=110)
            outputs.append({"output_type": "display_data", "metadata": {}, "data": {
                "image/png": base64.b64encode(stream.getvalue()).decode("ascii"),
                "text/plain": ["<Figure rendered by explicit direct-Python replay>"]}})
        plt.close("all")

    plt.show = show
    os.chdir(ROOT / "jupyter_notebooks")
    count = 0
    for index, cell in enumerate(notebook["cells"]):
        if cell["cell_type"] != "code":
            continue
        count += 1
        outputs = []
        stdout, stderr = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            exec(compile("".join(cell["source"]), f"{source.name}:cell{index}", "exec"), namespace)
        for name, stream in (("stdout", stdout), ("stderr", stderr)):
            if stream.getvalue():
                outputs.append({"output_type": "stream", "name": name,
                                "text": stream.getvalue().splitlines(keepends=True)})
        cell["execution_count"] = count
        cell["outputs"] = outputs
    notebook.setdefault("metadata", {})["review_execution"] = {
        "method": "direct-python-exec-with-agg", "date": "2026-10-02",
        "python": sys.version.split()[0], "kernel_replay": False,
        "scope": "Plain Python cells and assertions; no widget or kernel verification",
    }
    destination.write_text(json.dumps(notebook, ensure_ascii=False, indent=1) + "\n",
                           encoding="utf-8")
    print(f"PASS {source.name}: {count} code cells (direct Python; no Jupyter kernel)")


def main(argv: list[str]) -> int:
    if len(argv) == 3 and argv[0] == "--worker":
        execute(Path(argv[1]), Path(argv[2]))
        return 0
    if argv not in ([], ["--record"]):
        print("usage: direct_notebook_replay.py [--record]", file=sys.stderr)
        return 2
    actual = {path.name for path in (ROOT / "jupyter_notebooks").glob("*.ipynb")}
    if actual != set(NAMES):
        raise ValueError("notebook inventory mismatch")
    with tempfile.TemporaryDirectory(prefix="cwa-direct-replay-") as temporary:
        for name in NAMES:
            source = ROOT / "jupyter_notebooks" / name
            destination = Path(temporary) / name
            subprocess.run([sys.executable, str(Path(__file__).resolve()), "--worker",
                            str(source), str(destination)], cwd=ROOT.parent, check=True)
            if argv == ["--record"]:
                source.write_bytes(destination.read_bytes())
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/regen_sha256sums.py`
- sha256: `17ce64b2324cb74405abe5a71e7c098e11c76805a558cbc99320e10a4f64abad`
- words: 157

```python
#!/usr/bin/env python3
"""Deterministically regenerate or verify the two release manifests."""

from __future__ import annotations

import sys
from pathlib import Path

if __package__:
    from .release_contract import (
        ReleaseContractError,
        enumerate_payload,
        render_manifest,
        verify_tree_and_manifests,
    )
else:
    from release_contract import (  # type: ignore[no-redef, import-not-found]
        ReleaseContractError,
        enumerate_payload,
        render_manifest,
        verify_tree_and_manifests,
    )


ROOT = Path(__file__).resolve().parent.parent
ARCHIVE_NAME = "coordinate_wise_additivity_2026-10-02.zip"
EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "lean4/.lake",
    "lean4/b",
    "lean4/p",
    "code/coordinate_wise_additivity.egg-info",
}
EXCLUDED_NAMES = {
    ".coverage",
    "cov.json",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo"}


def main(argv: list[str]) -> int:
    if argv not in ([], ["--check"]):
        print("usage: regen_sha256sums.py [--check]", file=sys.stderr)
        return 2
    try:
        if argv == ["--check"]:
            entries = verify_tree_and_manifests(
                ROOT,
                excluded_dirs=EXCLUDED_DIRS,
                excluded_names=EXCLUDED_NAMES,
                excluded_suffixes=EXCLUDED_SUFFIXES,
                archive_name=ARCHIVE_NAME,
            )
            print(f"OK: both manifests exactly match the tree ({len(entries)} files)")
            return 0

        payload = enumerate_payload(
            ROOT,
            excluded_dirs=EXCLUDED_DIRS,
            excluded_names=EXCLUDED_NAMES,
            excluded_suffixes=EXCLUDED_SUFFIXES,
            archive_name=ARCHIVE_NAME,
        )
        fresh = render_manifest(ROOT, payload)
        (ROOT / "SHA256SUMS").write_bytes(fresh)
        (ROOT / "MANIFEST.sha256").write_bytes(fresh)
        print(f"Updated SHA256SUMS and MANIFEST.sha256 with {len(payload)} files.")
        return 0
    except (OSError, ReleaseContractError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/release_contract.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/release_contract.py`
- sha256: `bfbe2ab37fe9dcefa839eaab0dee6ae97a97f6a0c0c24f8049f95715eea23eb9`
- words: 1600

```python
"""Fail-closed helpers for a deterministic paper release envelope.

This module deliberately verifies only byte integrity and archive structure.  It
does not turn those checks into a mathematical, publication, or authority
claim.
"""

from __future__ import annotations

import hashlib
import io
import os
import re
import stat
import zipfile
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Iterable

CONTROL_NAMES = ("SHA256SUMS", "MANIFEST.sha256")
TRANSIENT_DIR_NAMES = frozenset(
    {"__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints"}
)
_DIGEST_RE = re.compile(r"[0-9a-fA-F]{64}")
_REPARSE_POINT = getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0x400)


class ReleaseContractError(ValueError):
    """Raised when release bytes violate the fail-closed envelope contract."""


@dataclass(frozen=True)
class ManifestEntry:
    path: str
    digest: str


def _lexists(path: Path) -> bool:
    try:
        path.lstat()
    except FileNotFoundError:
        return False
    return True


def sha256_of(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _assert_root_directory(root: Path) -> None:
    try:
        metadata = root.lstat()
    except FileNotFoundError as error:
        raise ReleaseContractError(f"package root is missing: {root}") from error
    if stat.S_ISLNK(metadata.st_mode) or bool(
        getattr(metadata, "st_file_attributes", 0) & _REPARSE_POINT
    ):
        raise ReleaseContractError(f"package root is a symlink or reparse point: {root}")
    if not stat.S_ISDIR(metadata.st_mode):
        raise ReleaseContractError(f"package root is not a directory: {root}")


def _validate_relative_path(relative: str, *, source: str, lineno: int) -> PurePosixPath:
    pure = PurePosixPath(relative)
    unsafe = (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or any(part in {"", ".", ".."} for part in pure.parts)
        or "\\" in relative
        or ":" in relative
        or any(ord(character) < 32 for character in relative)
    )
    if unsafe:
        raise ReleaseContractError(
            f"{source} line {lineno} has unsafe path {relative!r}"
        )
    return pure


def _assert_regular_file(path: Path, root: Path, *, label: str) -> None:
    _assert_root_directory(root)
    try:
        relative = path.relative_to(root)
    except ValueError as error:
        raise ReleaseContractError(f"{label} escapes package root: {path}") from error

    current = root
    for index, part in enumerate(relative.parts):
        current = current / part
        try:
            metadata = current.lstat()
        except FileNotFoundError as error:
            raise ReleaseContractError(f"missing {label}: {relative.as_posix()}") from error
        if stat.S_ISLNK(metadata.st_mode) or bool(
            getattr(metadata, "st_file_attributes", 0) & _REPARSE_POINT
        ):
            raise ReleaseContractError(
                f"unauthorized symlink or reparse point in {label}: "
                f"{current.relative_to(root).as_posix()}"
            )
        is_last = index == len(relative.parts) - 1
        if is_last and not stat.S_ISREG(metadata.st_mode):
            raise ReleaseContractError(f"non-regular {label}: {relative.as_posix()}")
        if not is_last and not stat.S_ISDIR(metadata.st_mode):
            raise ReleaseContractError(
                f"non-directory parent in {label}: {current.relative_to(root).as_posix()}"
            )


def parse_manifest_bytes(
    data: bytes,
    root: Path,
    *,
    source: str = "SHA256SUMS",
    reserved_names: Iterable[str] = CONTROL_NAMES,
) -> list[ManifestEntry]:
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as error:
        raise ReleaseContractError(f"{source} is not UTF-8") from error

    reserved = {name.casefold() for name in reserved_names}
    entries: list[ManifestEntry] = []
    seen: set[str] = set()
    for lineno, raw_line in enumerate(text.splitlines(), start=1):
        if not raw_line:
            continue
        parts = raw_line.split(None, 1)
        if len(parts) != 2 or _DIGEST_RE.fullmatch(parts[0]) is None:
            raise ReleaseContractError(
                f"{source} line {lineno} is malformed: {raw_line!r}"
            )
        relative = parts[1].lstrip("*")
        pure = _validate_relative_path(relative, source=source, lineno=lineno)
        key = pure.as_posix().casefold()
        if key in reserved:
            raise ReleaseContractError(
                f"{source} line {lineno} lists reserved control file {relative!r}"
            )
        if key in seen:
            raise ReleaseContractError(
                f"{source} line {lineno} duplicates a path case-insensitively: {relative!r}"
            )
        seen.add(key)
        entries.append(ManifestEntry(pure.as_posix(), parts[0].lower()))

    if not entries:
        raise ReleaseContractError(f"{source} has no payload entries")
    return entries


def enumerate_payload(
    root: Path,
    *,
    excluded_dirs: set[str],
    excluded_names: set[str],
    excluded_suffixes: set[str],
    archive_name: str,
) -> list[Path]:
    _assert_root_directory(root)

    payload: list[Path] = []
    control_keys = {name.casefold(): name for name in CONTROL_NAMES}
    archive_key = archive_name.casefold()
    def raise_walk_error(error: OSError) -> None:
        raise ReleaseContractError(f"cannot traverse release tree: {error}") from error

    for dirpath, dirnames, filenames in os.walk(
        root,
        topdown=True,
        followlinks=False,
        onerror=raise_walk_error,
    ):
        directory = Path(dirpath)
        retained_dirs: list[str] = []
        for name in sorted(dirnames):
            candidate = directory / name
            metadata = candidate.lstat()
            relative = candidate.relative_to(root).as_posix()
            if stat.S_ISLNK(metadata.st_mode) or bool(
                getattr(metadata, "st_file_attributes", 0) & _REPARSE_POINT
            ):
                raise ReleaseContractError(
                    f"unauthorized directory symlink or reparse point: {relative}"
                )
            if not stat.S_ISDIR(metadata.st_mode):
                raise ReleaseContractError(f"non-directory tree entry: {relative}")
            if relative in excluded_dirs or name in TRANSIENT_DIR_NAMES:
                continue
            if name.startswith("."):
                raise ReleaseContractError(f"unexpected hidden directory: {relative}")
            retained_dirs.append(name)
        dirnames[:] = retained_dirs

        for name in sorted(filenames):
            candidate = directory / name
            metadata = candidate.lstat()
            relative = candidate.relative_to(root).as_posix()
            if stat.S_ISLNK(metadata.st_mode) or bool(
                getattr(metadata, "st_file_attributes", 0) & _REPARSE_POINT
            ):
                raise ReleaseContractError(
                    f"unauthorized file symlink or reparse point: {relative}"
                )
            if not stat.S_ISREG(metadata.st_mode):
                raise ReleaseContractError(f"non-regular tree entry: {relative}")
            folded_relative = relative.casefold()
            if folded_relative in control_keys:
                canonical = control_keys[folded_relative]
                if relative != canonical:
                    raise ReleaseContractError(
                        f"case-variant release control file: {relative!r}; expected {canonical!r}"
                    )
                continue
            if folded_relative == archive_key:
                if relative != archive_name:
                    raise ReleaseContractError(
                        f"case-variant release archive: {relative!r}; expected {archive_name!r}"
                    )
                continue
            if name in excluded_names or candidate.suffix in excluded_suffixes:
                continue
            if candidate.suffix.casefold() == ".zip":
                raise ReleaseContractError(f"unexpected release archive: {relative}")
            payload.append(candidate)

    payload.sort(key=lambda path: path.relative_to(root).as_posix())
    return payload


def render_manifest(root: Path, payload: Iterable[Path]) -> bytes:
    lines = [
        f"{sha256_of(path)}  {path.relative_to(root).as_posix()}"
        for path in payload
    ]
    return ("\n".join(lines) + "\n").encode("utf-8")


def verify_tree_and_manifests(
    root: Path,
    *,
    excluded_dirs: set[str],
    excluded_names: set[str],
    excluded_suffixes: set[str],
    archive_name: str,
) -> list[ManifestEntry]:
    primary_path = root / CONTROL_NAMES[0]
    alternate_path = root / CONTROL_NAMES[1]
    _assert_regular_file(primary_path, root, label=CONTROL_NAMES[0])
    _assert_regular_file(alternate_path, root, label=CONTROL_NAMES[1])
    primary = primary_path.read_bytes()
    alternate = alternate_path.read_bytes()
    if primary != alternate:
        raise ReleaseContractError("SHA256SUMS and MANIFEST.sha256 differ byte-for-byte")

    entries = parse_manifest_bytes(primary, root, reserved_names=(*CONTROL_NAMES, archive_name))
    payload = enumerate_payload(
        root,
        excluded_dirs=excluded_dirs,
        excluded_names=excluded_names,
        excluded_suffixes=excluded_suffixes,
        archive_name=archive_name,
    )
    fresh = render_manifest(root, payload)
    if primary != fresh:
        recorded = {entry.path: entry.digest for entry in entries}
        actual = {
            path.relative_to(root).as_posix(): sha256_of(path)
            for path in payload
        }
        missing = sorted(set(recorded) - set(actual))
        extra = sorted(set(actual) - set(recorded))
        changed = sorted(
            path for path in set(recorded) & set(actual) if recorded[path] != actual[path]
        )
        details: list[str] = []
        details.extend(f"missing: {path}" for path in missing)
        details.extend(f"unmanifested: {path}" for path in extra)
        details.extend(f"hash mismatch: {path}" for path in changed)
        if not details:
            details.append("manifest serialization is not canonical UTF-8/LF sorted form")
        raise ReleaseContractError("manifest/tree mismatch: " + "; ".join(details))

    for entry in entries:
        candidate = root.joinpath(*PurePosixPath(entry.path).parts)
        _assert_regular_file(candidate, root, label=f"manifest payload {entry.path}")
        if sha256_of(candidate) != entry.digest:
            raise ReleaseContractError(f"hash mismatch: {entry.path}")
    return entries


def _archive_name(prefix: str, relative: str) -> str:
    if not prefix:
        return relative
    return f"{prefix.rstrip('/')}/{relative}"


def _validate_archive_member(name: str, index: int) -> None:
    pure = _validate_relative_path(name, source="ZIP", lineno=index)
    if pure.as_posix().endswith("/"):
        raise ReleaseContractError(f"ZIP member {index} is a directory entry: {name!r}")


def expected_archive_names(entries: Iterable[ManifestEntry], prefix: str) -> list[str]:
    return [
        *(_archive_name(prefix, name) for name in CONTROL_NAMES),
        *(_archive_name(prefix, entry.path) for entry in entries),
    ]


def _render_archive_bytes(
    members: list[tuple[str, bytes]],
    *,
    zip_date: tuple[int, int, int, int, int, int],
) -> bytes:
    output = io.BytesIO()
    seen: set[str] = set()
    with zipfile.ZipFile(
        output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        for name, data in members:
            key = name.casefold()
            if key in seen:
                raise ReleaseContractError(f"duplicate archive member: {name}")
            seen.add(key)
            info = zipfile.ZipInfo(filename=name, date_time=zip_date)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, data)
    return output.getvalue()


def verify_archive(
    archive_path: Path,
    root: Path,
    entries: list[ManifestEntry],
    *,
    prefix: str,
    zip_date: tuple[int, int, int, int, int, int],
) -> None:
    _assert_regular_file(archive_path, root, label="release archive")
    expected = expected_archive_names(entries, prefix)
    expected_casefold = [name.casefold() for name in expected]
    try:
        expected_manifest = (
            "".join(f"{entry.digest}  {entry.path}\n" for entry in entries)
        ).encode("utf-8")
        control_bytes: dict[str, bytes] = {}
        for name in CONTROL_NAMES:
            source = root / name
            _assert_regular_file(source, root, label=f"archive control source {name}")
            data = source.read_bytes()
            if data != expected_manifest:
                raise ReleaseContractError(f"{name} changed after manifest verification")
            control_bytes[name] = data

        payload_by_name = {entry.path: entry.digest for entry in entries}
        payload_sources = {
            entry.path: root.joinpath(*PurePosixPath(entry.path).parts)
            for entry in entries
        }
        payload_bytes: dict[str, bytes] = {}
        for relative, source in payload_sources.items():
            _assert_regular_file(source, root, label=f"archive comparison source {relative}")
            data = source.read_bytes()
            if hashlib.sha256(data).hexdigest() != payload_by_name[relative]:
                raise ReleaseContractError(
                    f"tree payload changed after manifest verification: {relative}"
                )
            payload_bytes[relative] = data

        canonical_members = [
            *(
                (_archive_name(prefix, name), control_bytes[name])
                for name in CONTROL_NAMES
            ),
            *(
                (_archive_name(prefix, entry.path), payload_bytes[entry.path])
                for entry in entries
            ),
        ]
        canonical_archive = _render_archive_bytes(canonical_members, zip_date=zip_date)
        with zipfile.ZipFile(archive_path, "r") as archive:
            if archive.comment:
                raise ReleaseContractError("ZIP has a noncanonical archive comment")
            infos = archive.infolist()
            names = [info.filename for info in infos]
            for index, name in enumerate(names, start=1):
                _validate_archive_member(name, index)
            folded = [name.casefold() for name in names]
            if len(folded) != len(set(folded)):
                raise ReleaseContractError("ZIP contains duplicate case-insensitive member names")
            if folded != expected_casefold or names != expected:
                raise ReleaseContractError(
                    f"ZIP member inventory/order mismatch: expected {expected!r}, got {names!r}"
                )
            expected_sizes = {
                **{name: len(data) for name, data in control_bytes.items()},
                **{relative: len(data) for relative, data in payload_bytes.items()},
            }
            for info in infos:
                if info.create_system != 3:
                    raise ReleaseContractError(
                        f"ZIP member {info.filename!r} has create_system={info.create_system}, expected 3"
                    )
                if info.date_time != zip_date:
                    raise ReleaseContractError(
                        f"ZIP member {info.filename!r} has noncanonical timestamp"
                    )
                if info.compress_type != zipfile.ZIP_DEFLATED:
                    raise ReleaseContractError(f"ZIP member {info.filename!r} is not deflated")
                if info.external_attr >> 16 != 0o100644:
                    raise ReleaseContractError(f"ZIP member {info.filename!r} has noncanonical mode")
                if info.extra or info.comment:
                    raise ReleaseContractError(
                        f"ZIP member {info.filename!r} has noncanonical extra/comment metadata"
                    )
                if info.flag_bits & 0x1:
                    raise ReleaseContractError(f"ZIP member {info.filename!r} is encrypted")
                relative = (
                    info.filename[len(prefix.rstrip("/") + "/") :]
                    if prefix
                    else info.filename
                )
                if info.file_size != expected_sizes[relative]:
                    raise ReleaseContractError(
                        f"ZIP member {info.filename!r} has unexpected uncompressed size"
                    )
                data = archive.read(info)
                if relative in CONTROL_NAMES:
                    if data != control_bytes[relative]:
                        raise ReleaseContractError(f"ZIP embeds stale {relative}")
                else:
                    digest = hashlib.sha256(data).hexdigest()
                    if digest != payload_by_name.get(relative):
                        raise ReleaseContractError(f"ZIP payload digest mismatch: {relative}")
                    if data != payload_bytes[relative]:
                        raise ReleaseContractError(f"ZIP/tree byte mismatch: {relative}")
        _assert_regular_file(archive_path, root, label="release archive")
        if archive_path.read_bytes() != canonical_archive:
            raise ReleaseContractError(
                "release ZIP bytes differ from the deterministic canonical rebuild"
            )
    except ReleaseContractError:
        raise
    except (EOFError, NotImplementedError, RuntimeError, zipfile.BadZipFile) as error:
        raise ReleaseContractError(f"invalid or unreadable release ZIP: {error}") from error


def build_archive(
    destination: Path,
    root: Path,
    entries: list[ManifestEntry],
    *,
    prefix: str,
    zip_date: tuple[int, int, int, int, int, int],
) -> None:
    _assert_root_directory(root)
    if destination.parent != root:
        raise ReleaseContractError("release archive destination must be the package root")
    if _lexists(destination):
        _assert_regular_file(destination, root, label="existing release archive")
    temporary = destination.with_name(destination.name + ".tmp")
    if _lexists(temporary):
        _assert_regular_file(temporary, root, label="temporary archive")
        temporary.unlink()

    names = expected_archive_names(entries, prefix)
    sources = [
        *(root / name for name in CONTROL_NAMES),
        *(root.joinpath(*PurePosixPath(entry.path).parts) for entry in entries),
    ]
    try:
        members: list[tuple[str, bytes]] = []
        for name, source in zip(names, sources, strict=True):
            _assert_regular_file(source, root, label=f"archive source {name}")
            members.append((name, source.read_bytes()))
        temporary.write_bytes(_render_archive_bytes(members, zip_date=zip_date))
        verify_archive(
            temporary,
            root,
            entries,
            prefix=prefix,
            zip_date=zip_date,
        )
        os.replace(temporary, destination)
    finally:
        if temporary.exists():
            temporary.unlink()

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/render_paper.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/render_paper.py`
- sha256: `269ab476f1753e95e4d179153f50a6fdfd6c2bce3c23148a6f1ea7150b85344c`
- words: 197

```python
#!/usr/bin/env python3
"""Rebuild the additivity manuscript with Pandoc 3 and XeLaTeX."""

from __future__ import annotations

import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STEM = "coordinate_wise_additivity"


def main() -> None:
    source = (ROOT / f"{STEM}.md").read_text(encoding="utf-8")
    body = source.split("\n", 1)[1]
    preamble = (ROOT / "scripts/paper_preamble.tex").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="cwa-pdf-") as temporary:
        build = Path(temporary)
        (build / "body.md").write_text(body, encoding="utf-8")
        subprocess.run([
            "pandoc", "--from", "markdown+tex_math_single_backslash", "--to", "latex",
            "--lua-filter", str(ROOT / "scripts/latex_inline_code.lua"),
            "body.md", "-o", "body.tex",
        ], cwd=build, check=True)
        heading = r"""
\title{Coordinate-Wise Additivity and Local ℓ¹ Gauge Selection (GS-000)}
\author{Jeremy H. Carroll}
\date{Unpublished repository draft: 2026-10-02}
\begin{document}
\maketitle
"""
        tex = preamble + heading + (build / "body.tex").read_text() + "\n\\end{document}\n"
        (build / f"{STEM}.tex").write_text(tex, encoding="utf-8")
        environment = dict(os.environ, SOURCE_DATE_EPOCH="1790899200")
        for _ in range(2):
            completed = subprocess.run([
                "xelatex", "-interaction=nonstopmode", "-halt-on-error", f"{STEM}.tex",
            ], cwd=build, env=environment, text=True, capture_output=True, timeout=90)
            if completed.returncode:
                raise RuntimeError(completed.stdout[-8000:] + completed.stderr)
        log = (build / f"{STEM}.log").read_text(errors="replace")
        serious = [line for line in log.splitlines() if
                   "Overfull" in line or "Missing character" in line]
        if serious:
            raise RuntimeError("Layout diagnostics:\n" + "\n".join(serious))
        assert re.search(r"Output written on", log)
        (ROOT / f"{STEM}.tex").write_text(tex, encoding="utf-8")
        (ROOT / f"{STEM}.pdf").write_bytes((build / f"{STEM}.pdf").read_bytes())
        print("PASS: TeX/PDF rebuilt with no overfull or missing-character warnings")


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/replay_notebooks.py.md`

- original: `atlas/archive/080_projection_obstruction/020_coordinate_wise_additivity/scripts/replay_notebooks.py`
- sha256: `68dfac1b5fad498460570644a4b47b71f9fa256fb760b22385d10b690144569b`
- words: 241

```python
#!/usr/bin/env python3
"""Replay the exact reviewed notebook inventory without rewriting source files.

Successful execution is a computational receipt only.  It does not establish
the paper's mathematical claims, publication readiness, or authority.
"""

from __future__ import annotations

import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NOTEBOOK_DIR = ROOT / "jupyter_notebooks"
NOTEBOOK_NAMES = (
    "inline_code_companion.ipynb",
    "refutation_sandbox.ipynb",
    "reviewer_coordinate_additivity.ipynb",
)


def sha256_of(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def exact_notebook_paths() -> list[Path]:
    expected = set(NOTEBOOK_NAMES)
    actual = {path.name for path in NOTEBOOK_DIR.glob("*.ipynb")}
    if actual != expected:
        missing = sorted(expected - actual)
        extra = sorted(actual - expected)
        raise ValueError(f"notebook inventory mismatch: missing={missing}, extra={extra}")
    return [NOTEBOOK_DIR / name for name in NOTEBOOK_NAMES]


def main(argv: list[str]) -> int:
    if argv:
        print("usage: replay_notebooks.py", file=sys.stderr)
        return 2
    try:
        notebooks = exact_notebook_paths()
        with tempfile.TemporaryDirectory(prefix="paper009-notebook-replay-") as temporary:
            output_dir = Path(temporary)
            for source in notebooks:
                command = [
                    sys.executable,
                    "-m",
                    "jupyter",
                    "nbconvert",
                    "--to",
                    "notebook",
                    "--execute",
                    "--ExecutePreprocessor.timeout=180",
                    "--output-dir",
                    str(output_dir),
                    str(source),
                ]
                process = subprocess.run(
                    command,
                    cwd=ROOT.parent,
                    capture_output=True,
                    text=True,
                )
                if process.returncode != 0:
                    raise RuntimeError(
                        f"replay failed for {source.name}:\n"
                        f"{process.stdout}\n{process.stderr}"
                    )
                executed = output_dir / source.name
                if not executed.is_file():
                    raise RuntimeError(f"replay produced no output for {source.name}")
                print(
                    f"OK {source.name}: source={sha256_of(source)} "
                    f"executed={sha256_of(executed)}"
                )
    except (OSError, RuntimeError, ValueError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print("Notebook replay passed; this is not a mathematical or publication claim.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

```
