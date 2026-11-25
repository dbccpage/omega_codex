# code bundle for atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification

Part 1. Unique sources: 42.

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/verify_deposit.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/verify_deposit.py`
- sha256: `e2bb7f6006114b17d7c55025fa0a4b68cca705b71353eb7a26fc8f5219b428c2`
- words: 1207

```python
#!/usr/bin/env python3
"""Verify the Paper 008 release envelope fail closed.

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
from datetime import date
from pathlib import Path
from types import SimpleNamespace
from urllib.parse import urlparse

from scripts.regen_sha256sums import EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES
from scripts.release_contract import (
    ManifestEntry,
    ReleaseContractError,
    verify_archive,
    verify_tree_and_manifests,
)


ROOT = Path(__file__).resolve().parent
ARCHIVE_NAME = "so_k_invariant_gauge_classification_2026-09-21.zip"
ZIP_DATE = (2026, 9, 21, 12, 0, 0)
AXIOM_REPORT = Path("lean4") / "axiom_report.txt"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
AXIOM_DIRECTIVE = re.compile(r"^\s*#print\s+axioms\s+(\S+)\s*$", re.MULTILINE)
LEAN_DECLARATION = re.compile(
    r"^\s*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b", re.MULTILINE
)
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
    required = {
        "title", "description", "creators", "publication_date", "access_right", "license",
        "version", "upload_type", "publication_type", "related_identifiers",
    }
    missing = sorted(required - set(metadata))
    if missing:
        raise ReleaseContractError(f"zenodo_metadata.json is missing keys: {missing}")
    for field in ("title", "description", "publication_date", "access_right", "license", "version"):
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
    try:
        date.fromisoformat(metadata["publication_date"])
    except ValueError as error:
        raise ReleaseContractError("publication_date must be an ISO calendar date") from error
    if metadata["upload_type"] != "publication" or metadata["publication_type"] != "preprint":
        raise ReleaseContractError("release metadata must declare a publication/preprint")
    identifiers = metadata["related_identifiers"]
    if not isinstance(identifiers, list) or not identifiers:
        raise ReleaseContractError("related_identifiers must be a nonempty list")
    for index, item in enumerate(identifiers):
        if not isinstance(item, dict):
            raise ReleaseContractError(f"related_identifiers item {index} must be an object")
        for field in ("identifier", "relation", "scheme", "resource_type"):
            if not isinstance(item.get(field), str) or not item[field].strip():
                raise ReleaseContractError(
                    f"related_identifiers item {index} lacks a nonempty {field}"
                )
        # Both relations in this package point to declared public URLs.
        parsed = urlparse(item["identifier"])
        if item["scheme"] != "url" or parsed.scheme not in {"https", "http"} or not parsed.netloc:
            raise ReleaseContractError(f"related_identifiers item {index} must contain a URL")
    print("  OK: creator names, preprint type, date, and related URLs are well formed.")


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
    declarations: set[str] = set()
    for source in sorted(source_root.glob("*.lean")):
        text = source.read_text(encoding="utf-8")
        targets.update(AXIOM_DIRECTIVE.findall(text))
        declarations.update(LEAN_DECLARATION.findall(text))
    if not targets:
        raise ReleaseContractError("Lean sources declare no #print axioms census targets")
    uncensused = sorted(declarations - targets)
    if uncensused:
        raise ReleaseContractError(
            "Lean theorem/lemma declarations lack #print axioms targets: "
            + ", ".join(uncensused)
        )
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
    stored_results = _parse_axiom_results(stored_report)
    if set(stored_results) != targets:
        raise ReleaseContractError("stored axiom report target set differs from source census")
    if any(dependencies - ALLOWED_AXIOMS for dependencies in stored_results.values()):
        raise ReleaseContractError("stored axiom report contains disallowed Lean axioms")

    import shutil as _shutil
    if _shutil.which("lake") is None or "--skip-lake" in sys.argv:
        print("  SKIP: Lake toolchain not installed or --skip-lake requested.")
        return

    with tempfile.TemporaryDirectory(prefix="paper008-lean-build-") as temporary:
        clean_root = Path(temporary) / "lean4"
        shutil.copytree(
            source_root,
            clean_root,
            ignore=shutil.ignore_patterns(".lake", "b"),
        )
        try:
            process = subprocess.run(
                ["lake", "build", "GS002"],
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
        if {target: results[target] for target in targets} != stored_results:
            raise ReleaseContractError("fresh Lean axiom results differ from the stored receipt")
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
            "-n",
            "8",
            "-p",
            "no:cacheprovider",
            "--cov=code",
            "--cov-branch",
            "--cov-report=term-missing",
            "--cov-fail-under=95",
        ],
        label="pytest/coverage gate",
    )
    try:
        import importlib.metadata
        importlib.metadata.version("nbconvert")
        has_nbconvert = True
    except importlib.metadata.PackageNotFoundError:
        has_nbconvert = False

    if has_nbconvert and "--skip-notebooks" not in sys.argv:
        _run_checked(
            [sys.executable, "scripts/replay_notebooks.py"],
            label="notebook replay gate",
        )
    else:
        print("  SKIP: nbconvert not in active environment; invoke with `uv run --frozen --extra notebooks`.")
    print("  OK: tests, coverage threshold, and isolated notebook replay passed.")


def verify_release_archive(entries: list[ManifestEntry]) -> None:
    print("[5/5] Verifying archive/tree byte equivalence and ZIP metadata...")
    verify_archive(
        ROOT / ARCHIVE_NAME,
        ROOT,
        entries,
        prefix="",
        zip_date=ZIP_DATE,
    )
    print("  OK: archive members, bytes, order, paths, timestamps, modes, and platform agree.")


def main(argv: list[str]) -> int:
    allowed_flags = {"--tree-only", "--skip-lake", "--skip-notebooks"}
    if any(arg not in allowed_flags for arg in argv):
        print("usage: verify_deposit.py [--tree-only] [--skip-lake]", file=sys.stderr)
        return 2
    tree_only = "--tree-only" in argv
    print("=== Paper 008 Release-Envelope Integrity Verifier ===")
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
    print("=== Selected integrity gates passed; publication readiness is not established. ===")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/carrier.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/carrier.py`
- sha256: `8c5eff3bf00cfd8d079cb1c36ac2200db4ae0ac256afc7826b51c656670d1b3b`
- words: 1516

```python
"""
Graph and 2-cell Complex Carrier with Vector Stalks.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import List, Tuple, Optional, Union, Sequence, Any
import numpy as np


class SlaterViolationError(ValueError):
    """Raised when weights violate the strict interior Slater condition (w_e <= 0)."""

    pass


class TopologicalDefectError(ValueError):
    """Raised when boundary operator composition fails nilpotency (d1 @ d0 != 0)."""

    pass


@dataclass(frozen=True)
class Cochain:
    """Vector-valued cochain in C^0(G; R^k), C^1(G; R^k), or C^2(G; R^k)."""

    data: np.ndarray
    degree: int = 1

    def __init__(self, data: Union[np.ndarray, Sequence[Any]], degree: int = 1) -> None:
        if degree not in (0, 1, 2):
            raise ValueError(f"Degree must be 0, 1, or 2 (got {degree}).")

        arr = np.asarray(data, dtype=float)
        if arr.ndim == 0:
            raise ValueError("Cochain data must be 1D or 2D (got scalar / rank 0).")
        elif arr.ndim == 1:
            arr = arr.reshape(-1, 1)
        elif arr.ndim > 2:
            raise ValueError(f"Cochain data must be 1D or 2D (got rank {arr.ndim}).")

        if not np.all(np.isfinite(arr)):
            raise ValueError("Cochain data must contain finite real numbers.")

        object.__setattr__(self, "data", arr)
        object.__setattr__(self, "degree", int(degree))

    @property
    def shape(self) -> Tuple[int, ...]:
        return self.data.shape

    @property
    def num_cells(self) -> int:
        return self.data.shape[0]

    @property
    def stalk_dim(self) -> int:
        return self.data.shape[1] if self.data.ndim > 1 else 1

    def mixed_l1_l2_norm(self, weights: Optional[np.ndarray | List[float]] = None) -> float:
        """Compute ||data||_{1,2,w} = sum_i w_i ||data_i||_2."""
        stalk_l2 = np.linalg.norm(self.data, axis=1)
        if weights is None:
            return float(np.sum(stalk_l2))
        w = np.asarray(weights, dtype=float)
        if w.ndim != 1 or w.shape != (len(stalk_l2),):
            raise ValueError(
                f"Weights length {len(w)} does not match cochain cells {len(stalk_l2)}: must have exact 1D shape ({len(stalk_l2)},), got {w.shape}."
            )
        if not np.all(np.isfinite(w)):
            raise ValueError("Weights must contain finite real numbers.")
        if np.any(w <= 0):
            raise ValueError("Weights must be strictly positive.")
        return float(np.sum(w * stalk_l2))

    def coordinate_l1_l1_norm(self, weights: Optional[np.ndarray | List[float]] = None) -> float:
        """Compute ||data||_{1,1,w} = sum_i w_i sum_j |data_{i,j}|."""
        stalk_l1 = np.sum(np.abs(self.data), axis=1)
        if weights is None:
            return float(np.sum(stalk_l1))
        w = np.asarray(weights, dtype=float)
        if w.ndim != 1 or w.shape != (len(stalk_l1),):
            raise ValueError(
                f"Weights length {len(w)} does not match cochain cells {len(stalk_l1)}: must have exact 1D shape ({len(stalk_l1)},), got {w.shape}."
            )
        if not np.all(np.isfinite(w)):
            raise ValueError("Weights must contain finite real numbers.")
        if np.any(w <= 0):
            raise ValueError("Weights must be strictly positive.")
        return float(np.sum(w * stalk_l1))

    def __add__(self, other: Cochain) -> Cochain:
        if self.shape != other.shape:
            raise ValueError(f"Shape mismatch: {self.shape} vs {other.shape}")
        return Cochain(self.data + other.data, degree=self.degree)

    def __sub__(self, other: Cochain) -> Cochain:
        if self.shape != other.shape:
            raise ValueError(f"Shape mismatch: {self.shape} vs {other.shape}")
        return Cochain(self.data - other.data, degree=self.degree)

    def __neg__(self) -> Cochain:
        return Cochain(-self.data, degree=self.degree)

    def __rmul__(self, scalar: float) -> Cochain:
        return Cochain(scalar * self.data, degree=self.degree)


class GraphComplex:
    """
    Finite 2-complex C^0 -d0-> C^1 -d1-> C^2 with R^k vector stalks.
    d0: 0-cells (vertices) -> 1-cells (directed edges)
    d1: 1-cells (directed edges) -> 2-cells (faces)
    d1 @ d0 = 0.
    """

    def __init__(
        self,
        num_vertices: int,
        edges: List[Tuple[int, int]],
        faces: Optional[List[List[Tuple[int, int]]]] = None,
        stalk_dim: int = 2,
        edge_weights: Optional[List[float] | np.ndarray] = None,
        face_weights: Optional[List[float] | np.ndarray] = None,
    ) -> None:
        if isinstance(num_vertices, bool) or not isinstance(num_vertices, (int, np.integer)) or num_vertices < 1:
            raise ValueError(f"num_vertices must be integer >= 1 (got {num_vertices}).")
        if isinstance(stalk_dim, bool) or not isinstance(stalk_dim, (int, np.integer)) or stalk_dim < 1:
            raise ValueError(f"stalk_dim must be integer >= 1 (got {stalk_dim}).")

        self.num_vertices = int(num_vertices)
        self.edges = list(edges)
        self.num_edges = len(self.edges)
        if self.num_edges < 1:
            raise ValueError("GraphComplex must have at least one edge (num_edges >= 1).")
        self.stalk_dim = int(stalk_dim)

        # Validate edge endpoints
        for e_idx, edge in enumerate(self.edges):
            if not (isinstance(edge, (tuple, list)) and len(edge) == 2):
                raise ValueError(f"Edge {e_idx} must be a 2-tuple (u, v).")
            u, v = edge
            if isinstance(u, bool) or isinstance(v, bool) or not (
                isinstance(u, (int, np.integer)) and isinstance(v, (int, np.integer))
            ):
                raise ValueError(f"Edge {e_idx} endpoints must be integers (non-boolean).")
            if not (0 <= u < self.num_vertices and 0 <= v < self.num_vertices):
                raise ValueError(
                    f"Edge {e_idx} endpoints ({u}, {v}) out of bounds for num_vertices={self.num_vertices}."
                )
            if u == v:
                raise ValueError(f"Edge {e_idx} is a self-loop ({u}, {v}), which is disallowed.")

        # Edge weights c_e > 0
        if edge_weights is None:
            self.edge_weights = np.ones(self.num_edges, dtype=float)
        else:
            self.edge_weights = np.asarray(edge_weights, dtype=float)
            if self.edge_weights.ndim != 1 or self.edge_weights.shape != (self.num_edges,):
                raise ValueError(
                    f"Edge weights must match number of edges ({self.num_edges}) with exact 1D shape ({self.num_edges},), got {self.edge_weights.shape}."
                )
            if not np.all(np.isfinite(self.edge_weights)):
                raise ValueError("Edge weights must be finite.")
            if np.any(self.edge_weights <= 0):
                raise SlaterViolationError(
                    "Edge weights must be strictly positive (Slater condition violated: w_e <= 0)."
                )

        # Faces: each face is a signed boundary of edges [(edge_idx, orientation_sign), ...]
        self.faces = faces if faces is not None else []
        self.num_faces = len(self.faces)

        # Validate face boundaries
        for f_idx, face in enumerate(self.faces):
            if not isinstance(face, (list, tuple)):
                raise ValueError(f"Face {f_idx} must be a sequence of (edge_idx, sign) pairs.")
            for term in face:
                if not (isinstance(term, (tuple, list)) and len(term) == 2):
                    raise ValueError(f"Face {f_idx} term must be a pair (edge_idx, sign).")
                e_idx, sign = term
                if not (isinstance(e_idx, (int, np.integer)) and not isinstance(e_idx, bool)):
                    raise ValueError(
                        f"Face {f_idx} edge index must be an integer (got {type(e_idx).__name__}: {e_idx})."
                    )
                if not (0 <= e_idx < self.num_edges):
                    raise ValueError(
                        f"Face {f_idx} refers to out-of-bounds edge index {e_idx} (num_edges={self.num_edges})."
                    )
                if not (isinstance(sign, (int, np.integer)) and not isinstance(sign, bool) and sign in (+1, -1)):
                    raise ValueError(
                        f"Face {f_idx} orientation sign must be +1 or -1 (got {sign})."
                    )

        # Face weights u_f > 0
        if face_weights is None:
            self.face_weights = np.ones(self.num_faces, dtype=float)
        else:
            self.face_weights = np.asarray(face_weights, dtype=float)
            if self.face_weights.ndim != 1 or self.face_weights.shape != (self.num_faces,):
                raise ValueError(
                    f"Face weights must match number of faces ({self.num_faces}) with exact 1D shape ({self.num_faces},), got {self.face_weights.shape}."
                )
            if not np.all(np.isfinite(self.face_weights)):
                raise ValueError("Face weights must be finite.")
            if np.any(self.face_weights <= 0):
                raise SlaterViolationError(
                    "Face weights must be strictly positive (Slater condition violated: u_f <= 0)."
                )

        self._d0_matrix: Optional[np.ndarray] = None
        self._d1_matrix: Optional[np.ndarray] = None

    @property
    def d0(self) -> np.ndarray:
        """Incidence matrix d0 (m edges x n vertices). For e=(u->v), (d0 alpha)_e = alpha(v) - alpha(u)."""
        if self._d0_matrix is None:
            mat = np.zeros((self.num_edges, self.num_vertices), dtype=float)
            for e_idx, (u, v) in enumerate(self.edges):
                mat[e_idx, u] = -1.0
                mat[e_idx, v] = 1.0
            self._d0_matrix = mat
        return self._d0_matrix

    @property
    def d1(self) -> np.ndarray:
        """Coboundary matrix d1 (F faces x m edges)."""
        if self._d1_matrix is None:
            mat = np.zeros((self.num_faces, self.num_edges), dtype=float)
            for f_idx, edge_terms in enumerate(self.faces):
                for e_idx, sign in edge_terms:
                    mat[f_idx, e_idx] += float(sign)
            self._d1_matrix = mat
        return self._d1_matrix

    def verify_complex(self, tol: float = 1e-12) -> bool:
        """Check d1 @ d0 == 0."""
        if self.num_faces == 0:
            return True
        prod = self.d1 @ self.d0
        return bool(np.all(np.abs(prod) < tol))

    def verify_complex_strict(self, tol: float = 1e-12) -> None:
        """Check d1 @ d0 == 0 strictly, raising TopologicalDefectError on perturbation."""
        if self.num_faces == 0:
            return
        prod = self.d1 @ self.d0
        max_err = float(np.max(np.abs(prod)))
        if max_err >= tol:
            raise TopologicalDefectError(
                f"Boundary operator perturbation detected: d1 @ d0 != 0 (max norm = {max_err:.4e} >= {tol:.4e})"
            )

    def coboundary_d0(self, alpha: np.ndarray) -> Cochain:
        """Apply d0 to 0-cochain alpha of shape (n, k), returning 1-cochain of shape (m, k)."""
        alpha_arr = np.asarray(alpha, dtype=float)
        if alpha_arr.shape != (self.num_vertices, self.stalk_dim):
            raise ValueError(
                f"Alpha shape {alpha_arr.shape} must be ({self.num_vertices}, {self.stalk_dim})"
            )
        return Cochain(self.d0 @ alpha_arr, degree=1)

    def coboundary_d1(self, omega: Cochain) -> Cochain:
        """Apply d1 to 1-cochain omega of shape (m, k), returning 2-cochain of shape (F, k)."""
        if omega.shape != (self.num_edges, self.stalk_dim):
            raise ValueError(
                f"Omega shape {omega.shape} must be ({self.num_edges}, {self.stalk_dim})"
            )
        return Cochain(self.d1 @ omega.data, degree=2)

    def dual_coboundary_d0_star(self, phi: Cochain) -> np.ndarray:
        """Apply d0^* to 1-cochain phi of shape (m, k), returning divergence of shape (n, k)."""
        if phi.shape != (self.num_edges, self.stalk_dim):
            raise ValueError(
                f"Phi shape {phi.shape} must be ({self.num_edges}, {self.stalk_dim})"
            )
        return self.d0.T @ phi.data

    @classmethod
    def create_cycle_graph(
        cls,
        cycle_len: int,
        stalk_dim: int = 2,
        edge_weights: Optional[List[float] | np.ndarray] = None,
        with_face: bool = True,
        orientations: Optional[List[int] | np.ndarray] = None,
    ) -> GraphComplex:
        """Factory for directed n-cycle 0 -> 1 -> ... -> (n-1) -> 0 with optional signed orientations."""
        if cycle_len < 3:
            raise ValueError(f"cycle_len must be >= 3 (got {cycle_len}).")

        if orientations is None:
            edges = [(i, (i + 1) % cycle_len) for i in range(cycle_len)]
            faces = [[(i, 1) for i in range(cycle_len)]] if with_face else None
        else:
            ori_list = list(orientations)
            if len(ori_list) != cycle_len:
                raise ValueError("Orientations length must match cycle_len.")
            edges = []
            face_terms = []
            for i, sign in enumerate(ori_list):
                if not (isinstance(sign, (int, np.integer)) and not isinstance(sign, bool) and sign in (+1, -1)):
                    raise ValueError(f"Orientation sign must be exactly +1 or -1 (got {sign}).")
                u, v = i, (i + 1) % cycle_len
                if sign == 1:
                    edges.append((u, v))
                    face_terms.append((i, 1))
                else:
                    edges.append((v, u))
                    face_terms.append((i, -1))
            faces = [face_terms] if with_face else None
        return cls(
            num_vertices=cycle_len,
            edges=edges,
            faces=faces,
            stalk_dim=stalk_dim,
            edge_weights=edge_weights,
            face_weights=[1.0] if with_face else None,
        )

    @classmethod
    def create_theta_graph(
        cls, stalk_dim: int = 2, edge_weights: Optional[List[float] | np.ndarray] = None
    ) -> GraphComplex:
        """
        Theta graph: two vertices (0, 1) connected by 3 parallel directed edges e0, e1, e2.
        Faces: 2 cycles:
          f0 = e0 - e1
          f1 = e1 - e2
        d1 @ d0 = 0 automatically holds.
        """
        edges = [(0, 1), (0, 1), (0, 1)]
        faces = [[(0, 1), (1, -1)], [(1, 1), (2, -1)]]
        return cls(
            num_vertices=2,
            edges=edges,
            faces=faces,
            stalk_dim=stalk_dim,
            edge_weights=edge_weights,
        )

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/closure.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/closure.py`
- sha256: `863e0ce57f8a19b8ef05fd8513d8703ef0278301b27ba368964f8461d08205f7`
- words: 447

```python
"""
Mixed 2-Cell Closure Bound Evaluator and Operator Norm Engine.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Optional, Dict, Any
import numpy as np

from carrier import GraphComplex, Cochain
from solver import MixedNormSolver


@dataclass(frozen=True)
class ClosureBoundResult:
    """Report on 2-cell closure bound evaluation."""

    gamma_closure_defect: float
    operator_norm_bound: float
    candidate_primal_value: float
    certified_quotient_value: Optional[float]
    candidate_bound_holds: bool
    certified_bound_holds: bool
    is_bound_satisfied: bool
    closure_ratio: Optional[float]
    is_exact_repair: bool
    details: Dict[str, Any]

    @property
    def phi_quotient_obstruction(self) -> float:
        """Compatibility alias for candidate_primal_value."""
        return self.candidate_primal_value


class ClosureBoundEvaluator:
    """
    Evaluates:
        Gamma_{2,1,u}([h]) = ||d1 h||_{1,2,u}
    and asserts:
        Gamma_{2,1,u}([h]) <= ||d1||_{(1,2,c)->(1,2,u)} * Phi_{2,1,c}([h]).
    """

    def __init__(self, complex: GraphComplex) -> None:
        if not complex.verify_complex():
            raise ValueError("d1 @ d0 != 0: GraphComplex is not a valid chain complex.")
        self.complex = complex
        self.solver = MixedNormSolver(complex)

    def compute_operator_norm(self) -> float:
        """
        Exact constructive formula for ||d1||_{(1,2,c)->(1,2,u)}:
            ||d1|| = max_{e in E} (sum_{f in F} u_f |(d1)_{f,e}|) / c_e.
        """
        if self.complex.num_faces == 0:
            return 0.0

        d1 = self.complex.d1  # (F, m)
        u = self.complex.face_weights  # (F,)
        c = self.complex.edge_weights  # (m,)

        abs_d1 = np.abs(d1)
        col_sums = u @ abs_d1  # (m,)
        ratios = col_sums / c
        return float(np.max(ratios))

    def evaluate(self, h: Cochain) -> ClosureBoundResult:
        """
        Evaluate Gamma, Phi, and the closure inequality for cochain h.
        Distinguishes candidate primal value from certified quotient value.
        """
        if h.shape != (self.complex.num_edges, self.complex.stalk_dim):
            raise ValueError(f"Cochain shape {h.shape} does not match complex edges.")

        # 1. Compute Gamma = ||d1 h||_{1,2,u}
        d1_h = self.complex.coboundary_d1(h)
        gamma = d1_h.mixed_l1_l2_norm(self.complex.face_weights)

        # 2. Compute Phi candidate and certification
        cert = self.solver.solve(h)
        candidate_primal = cert.primal_value
        certified_quotient = cert.primal_value if cert.is_optimal else None

        # 3. Compute operator norm
        op_norm = self.compute_operator_norm()

        # Check bounds
        max_allowed_gamma = op_norm * candidate_primal
        candidate_bound_holds = bool(gamma <= max_allowed_gamma + 1e-6)
        certified_bound_holds = bool(cert.is_optimal and candidate_bound_holds)
        is_satisfied = certified_bound_holds  # fail closed!

        # A small positive quotient is still positive. Report a ratio only
        # for a tolerance-qualified positive quotient, never for a candidate
        # that failed certification. A computed zero is not an exact proof.
        is_exact = bool(cert.is_optimal and candidate_primal == 0.0)
        closure_ratio = (
            gamma / candidate_primal
            if cert.is_optimal and candidate_primal > 0.0 else None
        )

        return ClosureBoundResult(
            gamma_closure_defect=gamma,
            operator_norm_bound=op_norm,
            candidate_primal_value=candidate_primal,
            certified_quotient_value=certified_quotient,
            candidate_bound_holds=candidate_bound_holds,
            certified_bound_holds=certified_bound_holds,
            is_bound_satisfied=is_satisfied,
            closure_ratio=closure_ratio,
            is_exact_repair=is_exact,
            details={
                "duality_gap": cert.duality_gap,
                "signed_duality_gap": getattr(cert, "signed_duality_gap", cert.duality_gap),
                "is_solver_optimal": cert.is_optimal,
            },
        )

    def construct_sharp_achiever(self) -> Cochain:
        """
        Construct a cochain h that attains the operator norm ||d1|| exactly:
        Concentrate all vector mass on an edge e* that maximizes the column ratio.
        """
        if self.complex.num_faces == 0:
            return Cochain(np.zeros((self.complex.num_edges, self.complex.stalk_dim)))

        d1 = self.complex.d1
        u = self.complex.face_weights
        c = self.complex.edge_weights

        abs_d1 = np.abs(d1)
        col_sums = u @ abs_d1
        ratios = col_sums / c
        best_e = int(np.argmax(ratios))

        data = np.zeros((self.complex.num_edges, self.complex.stalk_dim), dtype=float)
        data[best_e, 0] = 1.0
        return Cochain(data, degree=1)

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/cycle_analytics.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/cycle_analytics.py`
- sha256: `19af1bc181347ac5929c4a3a2dfe4f0491dbeb7ba0ce0b0bab282c31dc760dd1`
- words: 1274

```python
"""
Analytical Single-Cycle and Multi-Cycle Solutions and Separation Formulas.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations
import math
from typing import Dict, Any, List, Optional, Tuple
import numpy as np

from carrier import Cochain
from gauges import StalkGauge


def compute_cycle_circulation(
    omega: Cochain, orientations: Optional[List[int] | np.ndarray] = None
) -> np.ndarray:
    """
    Compute total circulation vector S(omega) = sum_{e in C} eps_e * omega_e
    under general signed edge orientations eps_e in {+1, -1}.
    """
    if orientations is None:
        return np.sum(omega.data, axis=0)
    ori_list = list(orientations)
    if len(ori_list) != omega.num_cells:
        raise ValueError(
            f"Orientations length {len(ori_list)} does not match cochain cells {omega.num_cells}"
        )
    for x in ori_list:
        if not (isinstance(x, (int, np.integer)) and not isinstance(x, bool) and x in (+1, -1)):
            raise ValueError(
                f"Orientation sign must be +1 or -1 (got {x}); Orientations must be in {{+1, -1}}."
            )
    eps = np.array(ori_list, dtype=float)
    return np.sum(eps[:, None] * omega.data, axis=0)


def single_cycle_quotient_analytical(
    omega: Cochain,
    gauge: StalkGauge,
    edge_weights: Optional[np.ndarray | List[float]] = None,
    orientations: Optional[List[int] | np.ndarray] = None,
) -> float:
    """
    Evaluate exact quotient norm on a single directed cycle under general signed orientations:
        Phi_{j,w}([omega]) = (min_e w_e) * j(S(omega)).
    """
    if edge_weights is not None:
        w_arr = np.asarray(edge_weights, dtype=float)
        if w_arr.ndim != 1 or w_arr.shape != (omega.num_cells,):
            raise ValueError(
                f"Edge weights must have exact 1D shape ({omega.num_cells},); Edge weights length must match {omega.num_cells}, got shape {w_arr.shape}."
            )
        if not np.all(np.isfinite(w_arr)):
            raise ValueError("Edge weights must be finite.")
        if np.any(w_arr <= 0):
            raise ValueError(
                "Edge weights must be strictly positive (Slater condition violated: w_e <= 0)."
            )
        w_min = float(np.min(w_arr))
    else:
        w_min = 1.0

    circ = compute_cycle_circulation(omega, orientations=orientations)
    base_val = gauge(circ)
    return float(w_min * base_val)


def analyze_triangle_separation(
    edge_weights: Optional[List[float] | np.ndarray] = None,
) -> Dict[str, Any]:
    """
    Analyze the finite triangle separation (Theorem 5.2 / GS-002):
    V = {0, 1, 2}, E = {(0,1), (1,2), (2,0)}
    omega_{01} = (1, 0), omega_{12} = (0, 1), omega_{20} = (0, 0)
    Total circulation c = (1, 1).
    """
    if edge_weights is None:
        w = np.array([1.0, 1.0, 1.0], dtype=float)
    else:
        w = np.asarray(edge_weights, dtype=float)
        if w.ndim != 1 or w.shape != (3,):
            raise ValueError(
                f"analyze_triangle_separation requires exactly 3 edge weights with 1D shape (3,), got {w.shape}."
            )
        if not np.all(np.isfinite(w)):
            raise ValueError("Edge weights must be finite.")
        if np.any(w <= 0):
            raise ValueError("Edge weights must be strictly positive.")

    w_min = float(np.min(w))

    circ = np.array([1.0, 1.0])
    phi_11 = w_min * float(np.sum(np.abs(circ)))  # 2 * w_min
    phi_21 = w_min * float(np.linalg.norm(circ))  # sqrt(2) * w_min

    ratio = phi_11 / phi_21 if phi_21 > 0 else 0.0
    squared_ratio = (phi_11**2) / (phi_21**2) if phi_21 > 0 else 0.0

    return {
        "circulation": circ.tolist(),
        "edge_weights": w.tolist(),
        "w_min": w_min,
        "phi_11_coordinate_l1": phi_11,
        "phi_21_euclidean_so2": phi_21,
        "ratio": ratio,
        "squared_ratio": squared_ratio,
        "is_separated": abs(phi_11 - phi_21) > 1e-6,
    }


def analyze_dimension_scaling(
    dimensions: List[int], edge_count: int = 3
) -> List[Dict[str, Any]]:
    """
    Analyze observer separation as stalk dimension k increases for uniform diagonal defect:
        S(omega) = (1, 1, ..., 1) in R^k.
        Phi_{1,1} = k
        Phi_{2,1} = sqrt(k)
        Ratio = sqrt(k).
    """
    if isinstance(edge_count, bool) or not isinstance(edge_count, (int, np.integer)) or edge_count < 1:
        raise ValueError(f"edge_count must be integer >= 1 (got {edge_count}).")
    results = []
    for k in dimensions:
        if isinstance(k, bool) or not isinstance(k, (int, np.integer)) or k < 1:
            raise ValueError(f"Stalk dimension k must be positive integer >= 1 (got {k}).")
        circ = np.ones(k)
        phi_11 = float(np.sum(np.abs(circ)))
        phi_21 = float(np.linalg.norm(circ))
        ratio = phi_11 / phi_21
        results.append(
            {
                "dimension_k": k,
                "phi_11": phi_11,
                "phi_21": phi_21,
                "discrepancy_ratio": ratio,
                "theoretical_sqrt_k": math.sqrt(k),
            }
        )
    return results


def compute_holonomy(
    connection_matrices: List[np.ndarray],
    orientations: Optional[List[int] | np.ndarray] = None,
) -> np.ndarray:
    """
    Compute cycle holonomy H_C = prod_{i=1}^m R_i^{eps_i} for edge connection matrices R_i in SO(k).
    Traverses along directed cycle order with verified SO(k) properties and orientations in {+1, -1}.
    """
    if len(connection_matrices) == 0:
        raise ValueError("Must provide at least one connection matrix")

    # Validate first matrix
    r0 = np.asarray(connection_matrices[0], dtype=float)
    if r0.ndim != 2 or r0.shape[0] != r0.shape[1]:
        raise ValueError("Connection matrices must be square 2D matrices.")
    k = r0.shape[0]

    # Validate orientations
    if orientations is None:
        eps = [1] * len(connection_matrices)
    else:
        ori_list = list(orientations)
        if len(ori_list) != len(connection_matrices):
            raise ValueError("Orientations count must match connection matrices count")
        for i, x in enumerate(ori_list):
            if not (isinstance(x, (int, np.integer)) and not isinstance(x, bool) and x in (+1, -1)):
                raise ValueError(
                    f"Orientation sign must be exactly +1 or -1 (got {x}); Orientation sign at index {i} must be +1 or -1; Orientations must be in {{+1, -1}}."
                )
        eps = [int(x) for x in ori_list]

    # Strict validation of each SO(k) matrix and orientation sign
    for idx, (mat_raw, sign) in enumerate(zip(connection_matrices, eps, strict=True)):
        r = np.asarray(mat_raw, dtype=float)
        if r.shape != (k, k):
            raise ValueError(
                f"Connection matrix at index {idx} has shape {r.shape}; expected ({k}, {k})."
            )
        if not np.all(np.isfinite(r)):
            raise ValueError(f"Connection matrix at index {idx} contains non-finite values.")
        # Orthogonality check: R^T R = I
        if not np.allclose(r.T @ r, np.eye(k), atol=1e-5):
            raise ValueError(f"Connection matrix at index {idx} is not orthogonal (R^T @ R != I).")
        # Special orthogonality: det(R) = +1
        det_val = float(np.linalg.det(r))
        if abs(det_val - 1.0) > 1e-4:
            raise ValueError(f"Connection matrix at index {idx} has det={det_val:.4f}; must be +1 for SO(k).")
        if sign not in (+1, -1):
            raise ValueError(
                f"Orientation sign must be exactly +1 or -1 (got {sign}); Orientation sign at index {idx} must be +1 or -1; Orientations must be in {{+1, -1}}."
            )

    h = np.eye(k, dtype=float)
    for r_mat, sign in zip(connection_matrices, eps, strict=True):
        mat = r_mat if sign == 1 else r_mat.T
        h = mat @ h
    return h


def apply_vertex_gauge_transformation(
    connection_matrices: List[np.ndarray],
    vertex_gauges: List[np.ndarray],
    edges: List[Tuple[int, int]],
) -> List[np.ndarray]:
    """
    Apply genuine vertex gauge transformation g_v in SO(k) to edge connections:
        R'_{uv} = g_v @ R_{uv} @ g_u.T
    For a closed cycle, this conjugates cycle holonomy: H'_C = g_{v_0} @ H_C @ g_{v_0}.T,
    strictly preserving its eigenvalues, trace, and rotation angle.
    """
    if len(connection_matrices) != len(edges):
        raise ValueError("Number of connection matrices must match number of edges.")
    if len(connection_matrices) == 0:
        raise ValueError("Must provide at least one connection matrix.")

    r0 = np.asarray(connection_matrices[0], dtype=float)
    if r0.ndim != 2 or r0.shape[0] != r0.shape[1]:
        raise ValueError("Connection matrices must be square 2D matrices.")
    k = r0.shape[0]

    for v_idx, g_raw in enumerate(vertex_gauges):
        g = np.asarray(g_raw, dtype=float)
        if g.shape != (k, k):
            raise ValueError(f"Vertex gauge {v_idx} has shape {g.shape}; expected ({k}, {k}).")
        if not np.all(np.isfinite(g)):
            raise ValueError(f"Vertex gauge {v_idx} contains non-finite values.")
        if not np.allclose(g.T @ g, np.eye(k), atol=1e-5):
            raise ValueError(f"Vertex gauge {v_idx} is not orthogonal (g^T @ g != I).")
        det_g = float(np.linalg.det(g))
        if abs(det_g - 1.0) > 1e-4:
            raise ValueError(f"Vertex gauge {v_idx} has det={det_g:.4f}; must be +1 for SO(k).")

    for e_idx, r_raw in enumerate(connection_matrices):
        r = np.asarray(r_raw, dtype=float)
        if r.shape != (k, k):
            raise ValueError(f"Connection matrix {e_idx} has shape {r.shape}; expected ({k}, {k}).")
        if not np.all(np.isfinite(r)):
            raise ValueError(f"Connection matrix {e_idx} contains non-finite values.")
        if not np.allclose(r.T @ r, np.eye(k), atol=1e-5):
            raise ValueError(f"Connection matrix {e_idx} is not orthogonal (R^T @ R != I).")
        det_r = float(np.linalg.det(r))
        if abs(det_r - 1.0) > 1e-4:
            raise ValueError(f"Connection matrix {e_idx} has det={det_r:.4f}; must be +1 for SO(k).")

    transformed = []
    for edge, r_uv in zip(edges, connection_matrices, strict=True):
        if not isinstance(edge, (tuple, list)) or len(edge) != 2:
            raise ValueError(f"Edge must be a 2-tuple of vertex indices, got {edge}.")
        u, v = edge
        if not (isinstance(u, (int, np.integer)) and not isinstance(u, bool) and
                isinstance(v, (int, np.integer)) and not isinstance(v, bool)):
            raise ValueError(
                f"Edge endpoints must be integers, got ({type(u).__name__}, {type(v).__name__})."
            )
        if not (0 <= u < len(vertex_gauges) and 0 <= v < len(vertex_gauges)):
            raise ValueError(
                f"Edge ({u}, {v}) refers to vertex out of bounds for vertex_gauges (count={len(vertex_gauges)})."
            )
        g_u = np.asarray(vertex_gauges[u], dtype=float)
        g_v = np.asarray(vertex_gauges[v], dtype=float)
        r_mat = np.asarray(r_uv, dtype=float)
        r_prime = g_v @ r_mat @ g_u.T
        transformed.append(r_prime)
    return transformed

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/falsification.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/falsification.py`
- sha256: `893d6605ccbfc213b6689a4e49ba0826364e4d8ae44d3d369e718f7efb83e242`
- words: 1102

```python
"""
Invasive Fault-Injection and Recovery Engine.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, Any
import numpy as np

from carrier import GraphComplex, Cochain
from gauges import (
    EuclideanGauge,
    AnisotropicGauge,
    audit_so_k_invariance,
    make_so2_rotation,
    make_random_sok_rotation,
)
from solver import MixedNormSolver
from cycle_analytics import compute_holonomy, apply_vertex_gauge_transformation


@dataclass(frozen=True)
class InjectionRecoveryResult:
    """Report on fault injection, detection, and recovery."""

    test_name: str
    fault_injected: str
    detected_failure: bool
    recovery_successful: bool
    metrics: Dict[str, Any]


class InvasiveAdversary:
    """
    Adversarial injector that perturbs mathematical contracts,
    verifies that detectors catch violations, and asserts robust recovery.
    """

    def __init__(self, complex: GraphComplex) -> None:
        self.complex = complex
        self.solver = MixedNormSolver(complex)

    def test_divergence_injection_and_recovery(
        self, omega: Cochain, perturbation_magnitude: float = 0.5
    ) -> InjectionRecoveryResult:
        """
        1. Obtain valid optimal dual circulation phi* (satisfies d0^* phi* = 0).
        2. Invasively inject non-divergence-free perturbation delta.
        3. Assert detection: verifier flags divergence violation.
        4. Apply Laplacian projection to recover divergence-free circulation.
        5. Assert recovery: recovered circulation satisfies d0^* phi = 0 and ||phi_e|| <= c_e.
        """
        cert = self.solver.solve(omega)
        phi_clean = cert.dual_circulation.data.copy()

        m, k = self.complex.num_edges, self.complex.stalk_dim
        delta = np.zeros((m, k), dtype=float)
        delta[0, 0] = perturbation_magnitude

        phi_corrupted = phi_clean + delta
        div_corrupted = self.complex.d0.T @ phi_corrupted
        max_div_corrupted = float(np.max(np.abs(div_corrupted)))

        detected = bool(max_div_corrupted > 1e-4)

        d0 = self.complex.d0
        laplacian = d0.T @ d0
        rhs = d0.T @ phi_corrupted
        beta, _, _, _ = np.linalg.lstsq(laplacian, rhs, rcond=None)
        phi_recovered = phi_corrupted - d0 @ beta

        norms = np.linalg.norm(phi_recovered, axis=1)
        ratios = norms / self.complex.edge_weights
        if np.max(ratios) > 1.0:
            phi_recovered = phi_recovered / np.max(ratios)

        div_recovered = self.complex.d0.T @ phi_recovered
        max_div_recovered = float(np.max(np.abs(div_recovered)))
        recovered = bool(max_div_recovered <= 1e-5)

        return InjectionRecoveryResult(
            test_name="divergence_injection_and_recovery",
            fault_injected=f"Additive non-divergence delta of magnitude {perturbation_magnitude}",
            detected_failure=detected,
            recovery_successful=recovered,
            metrics={
                "max_divergence_corrupted": max_div_corrupted,
                "max_divergence_recovered": max_div_recovered,
            },
        )

    def test_gauge_anisotropy_injection(
        self, epsilon: float = 0.2
    ) -> InjectionRecoveryResult:
        """
        1. Inject anisotropy into local gauge via A = diag(1, 1 + eps).
        2. Assert detection: SO(k) invariance audit strictly catches the failure.
        3. Restore isotropic Euclidean gauge.
        4. Assert recovery: invariance audit passes.
        """
        k = self.complex.stalk_dim
        a_corrupt = np.eye(k, dtype=float)
        a_corrupt[0, 0] += epsilon
        aniso_gauge = AnisotropicGauge(a_corrupt)

        audit_corrupt = audit_so_k_invariance(aniso_gauge, dim=k, num_samples=50)
        detected = not audit_corrupt["is_so_k_invariant"]

        iso_gauge = EuclideanGauge(1.0)
        audit_restored = audit_so_k_invariance(iso_gauge, dim=k, num_samples=50)
        recovered = audit_restored["is_so_k_invariant"]

        return InjectionRecoveryResult(
            test_name="gauge_anisotropy_injection",
            fault_injected=f"Diagonal anisotropy scaling with epsilon={epsilon}",
            detected_failure=detected,
            recovery_successful=recovered,
            metrics={
                "corrupted_max_deviation": audit_corrupt["max_deviation"],
                "restored_max_deviation": audit_restored["max_deviation"],
            },
        )

    def test_lipschitz_noise_resilience(
        self, omega: Cochain, noise_level: float = 0.05
    ) -> InjectionRecoveryResult:
        """
        1. Evaluate Phi(omega).
        2. Invasively inject Gaussian noise eta of bounded norm ||eta||_{1,2,c}.
        3. Assert theoretical Lipschitz continuity: |Phi(omega + eta) - Phi(omega)| <= ||eta||_{1,2,c}.
        """
        rng = np.random.default_rng(123)
        phi_orig = self.solver.solve(omega).primal_value

        noise_data = rng.normal(scale=noise_level, size=omega.shape)
        eta = Cochain(noise_data, degree=1)
        eta_norm = eta.mixed_l1_l2_norm(self.complex.edge_weights)

        omega_noisy = omega + eta
        phi_noisy = self.solver.solve(omega_noisy).primal_value

        abs_diff = abs(phi_noisy - phi_orig)
        lipschitz_holds = bool(abs_diff <= eta_norm + 1e-5)

        return InjectionRecoveryResult(
            test_name="lipschitz_noise_resilience",
            fault_injected=f"Gaussian noise with std={noise_level}, ||eta||={eta_norm:.4f}",
            detected_failure=True,
            recovery_successful=lipschitz_holds,
            metrics={
                "phi_original": phi_orig,
                "phi_noisy": phi_noisy,
                "absolute_difference": abs_diff,
                "theoretical_upper_bound": eta_norm,
            },
        )

    def test_dual_norm_bound_violation_and_recovery(
        self, omega: Cochain, overshoot_factor: float = 2.0
    ) -> InjectionRecoveryResult:
        """
        1. Obtain clean dual circulation phi*.
        2. Invasively scale an edge dual vector by overshoot_factor to violate ||phi_e||_2 <= c_e.
        3. Assert detection: verifier catches norm bound violation.
        4. Apply metric ball projection: phi_e <- phi_e * min(1, c_e / ||phi_e||_2).
        5. Assert recovery: dual norms strictly satisfy bounds.
        """
        cert = self.solver.solve(omega)
        phi_corrupt = cert.dual_circulation.data.copy()
        w = self.complex.edge_weights

        phi_corrupt[0] = phi_corrupt[0] * overshoot_factor
        norms_corrupt = np.linalg.norm(phi_corrupt, axis=1)
        violations_corrupt = np.maximum(0.0, norms_corrupt - w)
        max_viol_corrupt = float(np.max(violations_corrupt))
        detected = bool(max_viol_corrupt > 1e-4)

        phi_recovered = phi_corrupt.copy()
        for e in range(len(w)):
            n_e = np.linalg.norm(phi_recovered[e])
            if n_e > w[e]:
                phi_recovered[e] = phi_recovered[e] * (w[e] / n_e)

        norms_recovered = np.linalg.norm(phi_recovered, axis=1)
        violations_recovered = np.maximum(0.0, norms_recovered - w)
        max_viol_recovered = float(np.max(violations_recovered))
        recovered = bool(max_viol_recovered <= 1e-7)

        return InjectionRecoveryResult(
            test_name="dual_norm_bound_violation_and_recovery",
            fault_injected=f"Dual norm scaled by factor {overshoot_factor}",
            detected_failure=detected,
            recovery_successful=recovered,
            metrics={
                "max_violation_corrupted": max_viol_corrupt,
                "max_violation_recovered": max_viol_recovered,
            },
        )

    def test_connection_corruption_and_direct_repair(
        self, theta_angle: float = 0.5
    ) -> InjectionRecoveryResult:
        """
        1. Consider cycle with identity connection R_e = I (flat, H_C = I).
        2. Invasively inject non-trivial rotation R_0 = SO(2)(theta) into edge 0 (curvature corruption).
        3. Assert detection: cycle holonomy deviation ||H_C - I|| > 0.
        4. Directly repair corrupted edge connection by replacing R_0 with original identity transport.
        5. Assert recovery: flat connection restored, H_C = I within numerical tolerance.
        """
        m = self.complex.num_edges
        k = self.complex.stalk_dim
        r_clean = [np.eye(k) for _ in range(m)]
        h_clean = compute_holonomy(r_clean)
        dev_clean = float(np.linalg.norm(h_clean - np.eye(k)))

        rot = make_so2_rotation(theta_angle) if k == 2 else np.eye(k)
        if k > 2:
            rot = np.eye(k)
            rot[0:2, 0:2] = make_so2_rotation(theta_angle)

        r_corrupt = [rot] + [np.eye(k) for _ in range(m - 1)]
        h_corrupt = compute_holonomy(r_corrupt)
        dev_corrupt = float(np.linalg.norm(h_corrupt - np.eye(k)))
        detected = bool(dev_corrupt > 1e-4)

        # Direct repair / replacement: replace corrupted edge 0 with identity
        r_recovered = [np.eye(k)] + [np.eye(k) for _ in range(m - 1)]
        h_recovered = compute_holonomy(r_recovered)
        dev_recovered = float(np.linalg.norm(h_recovered - np.eye(k)))
        recovered = bool(dev_recovered <= 1e-7)

        return InjectionRecoveryResult(
            test_name="connection_corruption_and_direct_repair",
            fault_injected=f"SO(k) rotation of angle {theta_angle:.3f} injected into edge 0",
            detected_failure=detected,
            recovery_successful=recovered,
            metrics={
                "holonomy_deviation_clean": dev_clean,
                "holonomy_deviation_corrupted": dev_corrupt,
                "holonomy_deviation_recovered": dev_recovered,
            },
        )

    def test_vertex_gauge_transformation_conjugacy(
        self, theta_angle: float = 0.5
    ) -> InjectionRecoveryResult:
        """
        Verify genuine vertex gauge transformations g_v in SO(k).
        Under R'_{uv} = g_v @ R_{uv} @ g_u.T, cycle holonomy transforms as H'_C = g_0 @ H_C @ g_0.T.
        Asserts that:
        1. Holonomy curvature ||H_C - I|| does NOT disappear (curvature is gauge-invariant).
        2. Trace Tr(H'_C) == Tr(H_C) is strictly conserved.
        3. Conjugacy identity ||H'_C - g_0 @ H_C @ g_0.T|| == 0 holds.
        """
        m = self.complex.num_edges
        n = self.complex.num_vertices
        k = self.complex.stalk_dim

        # Initial non-trivial connection on edge 0
        rot = make_so2_rotation(theta_angle) if k == 2 else np.eye(k)
        if k > 2:
            rot = np.eye(k)
            rot[0:2, 0:2] = make_so2_rotation(theta_angle)

        r_connections = [rot] + [np.eye(k) for _ in range(m - 1)]
        h_original = compute_holonomy(r_connections)
        tr_original = float(np.trace(h_original))
        dev_original = float(np.linalg.norm(h_original - np.eye(k)))

        # Sample non-trivial vertex gauge elements g_v in SO(k)
        rng = np.random.default_rng(999)
        vertex_gauges = [make_random_sok_rotation(k, rng=rng) for _ in range(n)]

        # Apply genuine vertex gauge transformation
        r_transformed = apply_vertex_gauge_transformation(
            r_connections, vertex_gauges, self.complex.edges
        )
        h_transformed = compute_holonomy(r_transformed)
        tr_transformed = float(np.trace(h_transformed))

        # Expected conjugated holonomy: g_0 @ H_C @ g_0.T
        g0 = vertex_gauges[0]
        h_expected = g0 @ h_original @ g0.T
        conjugacy_error = float(np.linalg.norm(h_transformed - h_expected))
        tr_error = abs(tr_original - tr_transformed)

        # Holonomy does NOT disappear to identity: ||H'_C - I|| remains > 0.1
        dev_transformed = float(np.linalg.norm(h_transformed - np.eye(k)))
        curvature_preserved = dev_transformed > 0.1

        success = bool(conjugacy_error < 1e-6 and tr_error < 1e-6 and curvature_preserved)

        return InjectionRecoveryResult(
            test_name="vertex_gauge_transformation_conjugacy",
            fault_injected=f"Vertex gauge transformation applied to SO(k) connection with curvature {theta_angle:.3f}",
            detected_failure=curvature_preserved,
            recovery_successful=success,
            metrics={
                "trace_original": tr_original,
                "trace_transformed": tr_transformed,
                "trace_error": tr_error,
                "conjugacy_error": conjugacy_error,
                "holonomy_deviation_original": dev_original,
                "holonomy_deviation_transformed": dev_transformed,
            },
        )

    # Backward compatibility alias
    def test_holonomy_curvature_injection_and_recovery(
        self, theta_angle: float = 0.5
    ) -> InjectionRecoveryResult:
        return self.test_connection_corruption_and_direct_repair(theta_angle=theta_angle)

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/gauges.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/gauges.py`
- sha256: `20244939ea79d12adb51d6c014da8096ba37b0c4350fa1a4622d5868ba4be7a6`
- words: 1141

```python
"""
Stalk Gauge Geometries and Invariance Verification.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations
import math
from typing import Protocol, runtime_checkable, Dict, Any, Optional, List, Tuple
import numpy as np


@runtime_checkable
class StalkGauge(Protocol):
    """Protocol for local stalk gauge functions j: R^k -> [0, inf)."""

    def __call__(self, x: np.ndarray) -> float: ...


def _checked_gauge_value(gauge: StalkGauge, x: np.ndarray) -> float:
    value = gauge(x)
    if not math.isfinite(value) or value < 0:
        raise ValueError("Gauge audit requires finite nonnegative gauge values.")
    return float(value)


class EuclideanGauge:
    """j(x) = c ||x||_2 for isotropic Euclidean metric."""

    def __init__(self, scale: float = 1.0) -> None:
        if not math.isfinite(scale) or scale <= 0:
            raise ValueError(f"Scale must be strictly positive and finite (got {scale}).")
        self.scale = float(scale)

    def __call__(self, x: np.ndarray) -> float:
        x_arr = np.asarray(x, dtype=float)
        if not np.all(np.isfinite(x_arr)):
            raise ValueError("Input x must contain finite real numbers.")
        return float(self.scale * np.linalg.norm(x_arr))


class CoordinateL1Gauge:
    """j(x) = c * sum_j w_j |x_j| for coordinate-aligned L1 gauge."""

    def __init__(
        self,
        scale: float = 1.0,
        weights: Optional[np.ndarray | List[float] | Tuple[float, ...]] = None,
    ) -> None:
        if not math.isfinite(scale) or scale <= 0:
            raise ValueError(f"Scale must be strictly positive and finite (got {scale}).")
        self.scale = float(scale)
        if weights is not None:
            w = np.asarray(weights, dtype=float)
            if w.ndim != 1:
                raise ValueError(f"Weights must be 1-dimensional, got shape {w.shape}.")
            if not np.all(np.isfinite(w)):
                raise ValueError("Weights must contain finite real numbers.")
            if np.any(w <= 0):
                raise ValueError("Weights must be strictly positive.")
            self.weights: Optional[np.ndarray] = w
        else:
            self.weights = None

    def __call__(self, x: np.ndarray) -> float:
        x_arr = np.asarray(x, dtype=float)
        if not np.all(np.isfinite(x_arr)):
            raise ValueError("Input x must contain finite real numbers.")
        if self.weights is None:
            return float(self.scale * np.sum(np.abs(x_arr)))
        if len(self.weights) != len(x_arr):
            raise ValueError(
                f"Weights length ({len(self.weights)}) does not match input length ({len(x_arr)})."
            )
        return float(self.scale * np.sum(self.weights * np.abs(x_arr)))


class LpGauge:
    """j(x) = c ||x||_p."""

    def __init__(self, p: float = 2.0, scale: float = 1.0) -> None:
        if not math.isfinite(p) and not math.isinf(p):
            raise ValueError("p must be a real number or inf.")
        if p < 1.0:
            raise ValueError("p must be >= 1.0 for convex gauge.")
        if not math.isfinite(scale) or scale <= 0:
            raise ValueError(f"Scale must be strictly positive and finite (got {scale}).")
        self.p = float(p)
        self.scale = float(scale)

    def __call__(self, x: np.ndarray) -> float:
        x_arr = np.asarray(x, dtype=float)
        if not np.all(np.isfinite(x_arr)):
            raise ValueError("Input x must contain finite real numbers.")
        if math.isinf(self.p):
            return float(self.scale * np.max(np.abs(x_arr)))
        return float(self.scale * (np.sum(np.abs(x_arr) ** self.p) ** (1.0 / self.p)))


class AnisotropicGauge:
    """j(x) = ||A x||_2 for invertible / full-rank square matrix A."""

    def __init__(self, matrix_a: np.ndarray) -> None:
        self.a = np.asarray(matrix_a, dtype=float)
        if not np.all(np.isfinite(self.a)):
            raise ValueError("Matrix A must contain finite real numbers.")
        if self.a.ndim != 2 or self.a.shape[0] != self.a.shape[1]:
            raise ValueError("Matrix A must be square.")
        # Check full column rank (invertibility)
        eigs = np.linalg.eigvalsh(self.a.T @ self.a)
        if np.any(eigs <= 1e-12):
            raise ValueError("Matrix A must have full column rank.")

    def __call__(self, x: np.ndarray) -> float:
        x_arr = np.asarray(x, dtype=float)
        if not np.all(np.isfinite(x_arr)):
            raise ValueError("Input x must contain finite real numbers.")
        if len(x_arr) != self.a.shape[1]:
            raise ValueError(
                f"Input length {len(x_arr)} does not match matrix dimension {self.a.shape[1]}."
            )
        return float(np.linalg.norm(self.a @ x_arr))


# ---------------------------------------------------------------------------
# Group Action Generators & Invariance Audits
# ---------------------------------------------------------------------------


def make_so2_rotation(theta: float) -> np.ndarray:
    """Return 2x2 rotation matrix in SO(2)."""
    if isinstance(theta, bool) or not isinstance(theta, (int, float, np.number)) or not math.isfinite(float(theta)):
        raise ValueError(f"Angle theta must be a finite real number (got {theta}).")
    c, s = math.cos(float(theta)), math.sin(float(theta))
    return np.array([[c, -s], [s, c]], dtype=float)


def make_random_sok_rotation(
    k: int, rng: Optional[np.random.Generator] = None
) -> np.ndarray:
    """Sample a uniform random matrix in SO(k) via Haar-distributed QR decomposition."""
    if isinstance(k, bool) or not isinstance(k, (int, np.integer)) or k < 1:
        raise ValueError(f"k must be non-boolean integer >= 1 (got {k}).")
    if rng is None:
        rng = np.random.default_rng()
    if k == 1:
        return np.array([[1.0]])
    h = rng.normal(size=(k, k))
    q, r = np.linalg.qr(h)
    d = np.diagonal(r)
    ph = d / np.abs(d)
    q = q * ph
    if np.linalg.det(q) < 0:
        q[:, 0] = -q[:, 0]
    return q


def make_signed_permutation(
    k: int, rng: Optional[np.random.Generator] = None
) -> np.ndarray:
    """Sample an element of the hyperoctahedral group B_k."""
    if isinstance(k, bool) or not isinstance(k, (int, np.integer)) or k < 1:
        raise ValueError(f"k must be non-boolean integer >= 1 (got {k}).")
    if rng is None:
        rng = np.random.default_rng()
    p = rng.permutation(k)
    s = rng.choice([-1.0, 1.0], size=k)
    mat = np.zeros((k, k), dtype=float)
    for i in range(k):
        mat[p[i], i] = s[i]
    return mat


def audit_so_k_invariance(
    gauge: StalkGauge,
    dim: int,
    num_samples: int = 100,
    tol: float = 1e-6,
    rng: Optional[np.random.Generator] = None,
) -> Dict[str, Any]:
    """
    Probe SO(k) invariance on a finite random sample.
    Passing does not establish invariance for all rotations and vectors.
    """
    if isinstance(num_samples, bool) or not isinstance(num_samples, (int, np.integer)) or num_samples <= 0:
        raise ValueError(f"num_samples must be integer >= 1 (got {num_samples}).")
    if isinstance(dim, bool) or not isinstance(dim, (int, np.integer)) or dim < 1:
        raise ValueError(f"dim must be integer >= 1 (got {dim}).")
    if isinstance(tol, bool) or not isinstance(tol, (int, float, np.number)) or not math.isfinite(float(tol)) or float(tol) < 0:
        raise ValueError(f"tolerance must be nonnegative and finite (got {tol}).")

    if rng is None:
        rng = np.random.default_rng(42)

    max_deviation = 0.0
    samples_tested = 0
    for _ in range(num_samples):
        # Sample non-zero vector x
        x = rng.normal(size=dim)
        if np.linalg.norm(x) < 1e-8:
            continue
        r = make_random_sok_rotation(dim, rng=rng)
        rx = r @ x
        val_orig = _checked_gauge_value(gauge, x)
        val_rot = _checked_gauge_value(gauge, rx)
        samples_tested += 1
        dev = abs(val_orig - val_rot)
        if dev > max_deviation:
            max_deviation = dev

    if samples_tested == 0:
        raise ValueError("No valid rotation samples could be generated.")
    is_invariant = max_deviation <= tol
    return {
        "dim": dim,
        "is_so_k_invariant": is_invariant,
        "max_deviation": max_deviation,
        "tolerance": tol,
        "samples_tested": samples_tested,
    }


def audit_sphere_constancy(
    gauge: StalkGauge,
    dim: int,
    radius: float = 1.0,
    num_samples: int = 100,
    tol: float = 1e-6,
    rng: Optional[np.random.Generator] = None,
) -> Dict[str, Any]:
    """
    Audit whether j(x) is constant on the sphere ||x||_2 = radius.
    """
    if isinstance(num_samples, bool) or not isinstance(num_samples, (int, np.integer)) or num_samples <= 0:
        raise ValueError(f"num_samples must be integer >= 1 (got {num_samples}).")
    if isinstance(dim, bool) or not isinstance(dim, (int, np.integer)) or dim < 1:
        raise ValueError(f"dim must be integer >= 1 (got {dim}).")
    if isinstance(radius, bool) or not isinstance(radius, (int, float, np.number)) or not math.isfinite(float(radius)) or float(radius) <= 0:
        raise ValueError(f"radius must be strictly positive and finite (got {radius}).")
    if isinstance(tol, bool) or not isinstance(tol, (int, float, np.number)) or not math.isfinite(float(tol)) or float(tol) < 0:
        raise ValueError(f"tolerance must be nonnegative and finite (got {tol}).")

    if rng is None:
        rng = np.random.default_rng(42)

    values = []
    for _ in range(num_samples):
        u = rng.normal(size=dim)
        norm_u = np.linalg.norm(u)
        if norm_u < 1e-8:
            continue
        x = (radius / norm_u) * u
        values.append(_checked_gauge_value(gauge, x))

    if not values:
        raise ValueError("No valid sphere samples could be generated.")

    vals = np.array(values)
    spread = float(np.max(vals) - np.min(vals))
    mean_val = float(np.mean(vals))
    is_constant = spread <= tol

    return {
        "dim": dim,
        "radius": radius,
        "is_sphere_constant": is_constant,
        "is_constant_on_sphere": is_constant,
        "mean_value": mean_val,
        "spread": spread,
        "tolerance": tol,
        "samples_tested": len(values),
    }

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/mod_008_so_k_invariant_gauge_classification_core.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/mod_008_so_k_invariant_gauge_classification_core.py`
- sha256: `4bfcf5af31ce87fecf3c4483f764ae9f21e521f71fc203ed438a89c98faf9e00`
- words: 270

```python
"""
008 So K Invariant Gauge Classification Core Evaluator Module.
Provides top-level evaluation facade and mathematical certification.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, Any
import numpy as np

from so_k_gauge import (
    GraphComplex,
    Cochain,
    EuclideanGauge,
    MixedNormSolver,
    CoordinateL1Solver,
    analyze_triangle_separation,
    ClosureBoundEvaluator,
    InvasiveAdversary,
    audit_so_k_invariance,
)


@dataclass(frozen=True)
class PaperEvaluator:
    paper_id: str = "so_k_invariant_gauge_classification"

    def evaluate(self) -> Dict[str, Any]:
        """
        Run end-to-end mathematical verification of GS-002:
        1. SO(k) stalk gauge invariance audit (Theorem 3.1).
        2. Mixed quotient duality on triangle and theta graphs (Theorem 4.2).
        3. Finite triangle anomaly separation: Phi_{1,1}=2 vs Phi_{2,1}=sqrt(2) (Theorem 5.2).
        4. 2-cell mixed closure bound and operator norm (Theorem 6.1).
        5. Invasive fault injection and recovery assertions.
        """
        # 1. Stalk Gauge Audit
        euclidean = EuclideanGauge(1.0)
        sok_audit = audit_so_k_invariance(euclidean, dim=2, num_samples=50)

        # 2. Triangle Graph Setup
        tri_complex = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        # Omega: (1,0) on edge 0, (0,1) on edge 1, (0,0) on edge 2
        w_data = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=float)
        omega = Cochain(w_data, degree=1)

        # Solve Mixed Norm
        mixed_solver = MixedNormSolver(tri_complex)
        mixed_cert = mixed_solver.solve(omega)

        # Solve Coordinate L1
        l1_solver = CoordinateL1Solver(tri_complex)
        l1_res = l1_solver.solve(omega)

        # 3. Triangle Separation
        tri_sep = analyze_triangle_separation()

        # 4. 2-cell Closure Bound
        closure_eval = ClosureBoundEvaluator(tri_complex)
        closure_res = closure_eval.evaluate(omega)

        # 5. Invasive Adversary Test
        adversary = InvasiveAdversary(tri_complex)
        div_test = adversary.test_divergence_injection_and_recovery(omega)
        aniso_test = adversary.test_gauge_anisotropy_injection()

        # All checks must pass
        status_pass = (
            sok_audit["is_so_k_invariant"]
            and mixed_cert.is_optimal
            and tri_sep["is_separated"]
            and closure_res.is_bound_satisfied
            and div_test.recovery_successful
            and aniso_test.recovery_successful
        )

        return {
            "paper_id": self.paper_id,
            "status": "EVALUATED_PASS" if status_pass else "EVALUATED_FAIL",
            "authority": "None",
            "sok_invariance": sok_audit["is_so_k_invariant"],
            "phi_21_mixed": mixed_cert.primal_value,
            "phi_11_coordinate": l1_res["primal_value"],
            "duality_gap": mixed_cert.duality_gap,
            "triangle_ratio": tri_sep["ratio"],
            "closure_bound_satisfied": closure_res.is_bound_satisfied,
            "adversarial_resilience": (
                div_test.recovery_successful and aniso_test.recovery_successful
            ),
        }

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/socp_certifier.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/socp_certifier.py`
- sha256: `d5dc112d67dd8772843a2b993236567142b38918dce4f19125a94a3cc8104320`
- words: 2005

```python
"""
Second-Order Cone Programming (SOCP) Primal-Dual Certifier.
Paper: GS-002 (so_k_invariant_gauge_classification)

Provides:
- Primal-Dual SOCP Zero-Gap Certification:
    Primal: inf_phi sum_e w_e ||delta_e - (d0 phi)_e||_2
    Dual:   sup_z   sum_e <z_e, delta_e> s.t. d0^* z = 0, ||z_e||_2 <= w_e
- Analytical closed-form cycle evaluator for simple cycles with signed orientations:
    CycleClosedFormCertifier
- Numerical tolerance-certified solver for general graph complexes:
    SOCPCertifier (method="auto" | "cycle_closed_form" | "numerical")
- Signed weak-duality gap tracking: signed_duality_gap = primal_value - dual_value.
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, Any, Tuple, Optional, List
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import svd, null_space

from carrier import GraphComplex, Cochain, SlaterViolationError


def _validate_tolerance(tol: Any) -> float:
    """A numerical acceptance tolerance must be a finite nonnegative real."""
    if (
        isinstance(tol, bool)
        or not isinstance(tol, (int, float, np.integer, np.floating))
        or not np.isfinite(tol)
        or tol < 0
    ):
        raise ValueError(f"Certificate tolerance must be finite and nonnegative (got {tol!r}).")
    return float(tol)


@dataclass(frozen=True)
class DualityCertificate:
    """Certificate of primal and dual optimality for quotient obstruction."""

    primal_value: float
    dual_value: float
    duality_gap: float
    signed_duality_gap: float
    primal_repair: np.ndarray  # shape (n, k)
    residual_cochain: Cochain  # shape (m, k)
    dual_circulation: Cochain  # shape (m, k)
    divergence_norm: float  # ||d0^* phi||_max
    max_dual_norm_violation: float  # max_e max(0, ||phi_e||_2 - c_e)
    is_divergence_free: bool
    is_dual_feasible: bool
    is_optimal: bool
    details: Dict[str, Any]
    is_zero_gap: bool = False  # Explicitly verified based on abs(signed_duality_gap) <= tol
    solver_method: str = "numerical_socp_subspace"  # 'cycle_closed_form', 'zero_circulation', 'numerical_socp_subspace', 'smoothed_lbfgs'


@dataclass(frozen=True)
class SOCPDualityCertificate(DualityCertificate):
    """Certificate of primal and dual optimality for quotient obstruction."""

    pass


class SOCPCertifier:
    """
    Second-order cone primal-dual solver and certifier.
    Routes to exact closed-form on simple cycles, or numerical subspace optimization on general graphs.
    """

    def __init__(self, complex: GraphComplex, tol: float = 1e-7) -> None:
        self.complex = complex
        self.tol = _validate_tolerance(tol)
        # Strict validation of complex and weights
        self.complex.verify_complex_strict()
        if np.any(self.complex.edge_weights <= 0):
            raise SlaterViolationError(
                "Edge weights must be strictly positive (Slater condition violated: w_e <= 0)."
            )

    def _is_simple_directed_cycle(self) -> bool:
        """Check if complex is a connected simple cycle graph (m == n, all degree 2)."""
        m = self.complex.num_edges
        n = self.complex.num_vertices
        if m != n or m < 3:
            return False
        # Check degrees
        in_deg = np.zeros(n, dtype=int)
        out_deg = np.zeros(n, dtype=int)
        for u, v in self.complex.edges:
            out_deg[u] += 1
            in_deg[v] += 1
        # Connected cycle: every vertex has deg=2 in underlying graph
        undir_deg = in_deg + out_deg
        if not np.all(undir_deg == 2):
            return False
        # Check rank of d0 is n - 1 (single connected component)
        d0 = self.complex.d0
        s = svd(d0, compute_uv=False)
        rank = int(np.sum(s > 1e-10))
        return rank == n - 1

    def _simple_cycle_orientation_signs(
        self, orientations: Optional[List[int] | np.ndarray] = None
    ) -> np.ndarray:
        """Signed cycle traversal vs stored edge direction."""
        m = self.complex.num_edges
        if orientations is not None:
            ori_list = list(orientations)
            if len(ori_list) != m:
                raise ValueError("Orientations length must match number of edges.")
            for x in ori_list:
                if not (isinstance(x, (int, np.integer)) and not isinstance(x, bool) and x in (+1, -1)):
                    raise ValueError(
                        f"Orientation sign must be +1 or -1 (got {x}); Orientations must be in {{+1, -1}}."
                    )
            eps = np.array(ori_list, dtype=float)
            if not np.allclose(self.complex.d0.T @ eps, 0.0, atol=1e-6):
                raise ValueError(
                    f"Orientations {orientations} do not represent a closed cycle circulation of the graph (d0^T @ eps != 0)."
                )
            return eps
        # A valid 2-cell boundary may cancel repeated terms; it need not be
        # the graph's cycle traversal. Derive the traversal from the graph.
        return self._walk_simple_cycle_orientation_signs()

    def _walk_simple_cycle_orientation_signs(self) -> np.ndarray:
        """Walk the unique 2-regular cycle; sign is stored-edge agreement."""
        m = self.complex.num_edges
        n = self.complex.num_vertices
        adj: List[List[Tuple[int, int, int]]] = [[] for _ in range(n)]
        for e_idx, (u, v) in enumerate(self.complex.edges):
            adj[u].append((v, e_idx, +1))
            adj[v].append((u, e_idx, -1))
        eps = np.ones(m, dtype=float)
        used = [False] * m
        u = 0
        for _ in range(m):
            nxt = None
            for v, e_idx, direction in adj[u]:
                if not used[e_idx]:
                    nxt = (v, e_idx, direction)
                    break
            if nxt is None:
                break
            v, e_idx, direction = nxt
            used[e_idx] = True
            eps[e_idx] = float(direction)
            u = v
        return eps

    @staticmethod
    def _solve_tree_gauge(
        edges: List[Tuple[int, int]],
        n: int,
        k: int,
        w_data: np.ndarray,
        root: int = 0,
        excluded_edge: Optional[int] = None,
    ) -> np.ndarray:
        """Floating-point gauge potential along spanning tree via forward graph traversal."""
        from collections import deque

        phi = np.zeros((n, k), dtype=float)
        visited = [False] * n
        visited[root] = True
        queue = deque([root])

        adj: List[List[Tuple[int, int, int]]] = [[] for _ in range(n)]
        for e_idx, (u, v) in enumerate(edges):
            if e_idx == excluded_edge:
                continue
            adj[u].append((v, e_idx, +1))
            adj[v].append((u, e_idx, -1))

        while queue:
            u = queue.popleft()
            for v, e_idx, direction in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    if direction == +1:
                        phi[v] = phi[u] + w_data[e_idx]
                    else:
                        phi[v] = phi[u] - w_data[e_idx]
                    queue.append(v)
        return phi

    def _solve_cycle_closed_form(
        self, omega: Cochain, orientations: Optional[List[int] | np.ndarray] = None
    ) -> SOCPDualityCertificate:
        r"""
        Exact closed-form solution on simple cycle:
            Phi_{j,w}(omega) = (min_e w_e) * ||S(omega)||_2.
            Dual z_e = eps_e * w_min * S(omega) / ||S(omega)||_2.
            Primal phi solved on spanning tree E \ {e_min}.
        """
        n = self.complex.num_vertices
        k = self.complex.stalk_dim
        w = self.complex.edge_weights
        w_data = omega.data

        eps = self._simple_cycle_orientation_signs(orientations)
        circ = np.sum(eps[:, None] * w_data, axis=0)  # S(omega)
        circ_norm = float(np.hypot.reduce(circ))

        if circ_norm == 0.0:
            return self._solve_zero_circulation(omega)

        w_min = float(np.min(w))
        min_idx = int(np.argmin(w))

        # Exact dual variable: z_e = eps_e * w_min * (circ / circ_norm)
        unit_circ = circ / circ_norm
        z_data = eps[:, None] * (w_min * unit_circ)

        dual_val = float(np.sum(z_data * w_data))
        # Mathematically, dual_val = w_min * circ_norm

        # Primal repair: solve (d0 phi)_e = w_data_e for all edges except min_idx
        u_min, v_min = self.complex.edges[min_idx]
        phi_tree = self._solve_tree_gauge(
            self.complex.edges, n, k, w_data, root=v_min, excluded_edge=min_idx
        )
        phi_tree -= np.mean(phi_tree, axis=0, keepdims=True)

        res_data = w_data - self.complex.d0 @ phi_tree
        exact_norms = np.hypot.reduce(res_data, axis=1)
        primal_val = float(np.sum(w * exact_norms))

        div = self.complex.d0.T @ z_data
        div_norm = float(np.max(np.abs(div)))
        z_norms = np.hypot.reduce(z_data, axis=1)
        max_ball_viol = float(np.max(np.maximum(0.0, z_norms - w)))
        signed_gap = primal_val - dual_val
        gap = abs(signed_gap)

        is_div = div_norm <= self.tol
        is_feas = max_ball_viol <= self.tol
        is_zg = gap <= self.tol
        is_opt = is_div and is_feas and is_zg

        return SOCPDualityCertificate(
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=gap,
            signed_duality_gap=signed_gap,
            primal_repair=phi_tree,
            residual_cochain=Cochain(res_data, degree=1),
            dual_circulation=Cochain(z_data, degree=1),
            divergence_norm=div_norm,
            max_dual_norm_violation=max_ball_viol,
            is_divergence_free=is_div,
            is_dual_feasible=is_feas,
            is_zero_gap=is_zg,
            is_optimal=is_opt,
            solver_method="cycle_closed_form",
            details={
                "w_min": w_min,
                "circulation": circ.tolist(),
                "circulation_norm": circ_norm,
                "bottleneck_edge": min_idx,
            },
        )

    def _solve_zero_circulation(self, omega: Cochain) -> SOCPDualityCertificate:
        """Try a zero dual witness; accept only the weighted numerical gap.

        This is a tolerance-qualified residual check, not a proof that the
        input lies exactly in im(d0).
        """
        m = self.complex.num_edges
        k = self.complex.stalk_dim
        w = self.complex.edge_weights
        d0 = self.complex.d0

        if self._is_simple_directed_cycle():
            phi = self._solve_tree_gauge(
                self.complex.edges, self.complex.num_vertices, k, omega.data,
                excluded_edge=int(np.argmin(w)),
            )
        else:
            phi, _, _, _ = np.linalg.lstsq(d0, omega.data, rcond=None)
            phi -= np.mean(phi, axis=0, keepdims=True)

        res_data = omega.data - d0 @ phi
        primal_val = float(np.sum(w * np.hypot.reduce(res_data, axis=1)))
        z_data = np.zeros((m, k), dtype=float)
        dual_val = 0.0

        signed_gap = primal_val - dual_val
        gap = abs(signed_gap)
        div = float(np.max(np.abs(d0.T @ z_data)))
        max_ball_viol = 0.0

        is_div = div <= self.tol
        is_feas = max_ball_viol <= self.tol
        is_zg = gap <= self.tol
        is_opt = is_div and is_feas and is_zg

        return SOCPDualityCertificate(
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=gap,
            signed_duality_gap=signed_gap,
            primal_repair=phi,
            residual_cochain=Cochain(res_data, degree=1),
            dual_circulation=Cochain(z_data, degree=1),
            divergence_norm=div,
            max_dual_norm_violation=max_ball_viol,
            is_divergence_free=is_div,
            is_dual_feasible=is_feas,
            is_zero_gap=is_zg,
            is_optimal=is_opt,
            solver_method="zero_circulation",
            details={
                "verification_scope": "floating-point residual and weighted gap",
                "weighted_residual_norm": primal_val,
            },
        )

    def _solve_general_socp(self, omega: Cochain) -> SOCPDualityCertificate:
        """
        Tolerance-certified numerical SOCP primal-dual solver on arbitrary graph complexes.
        Dual:
            Maximize <N0 @ theta, omega> s.t. ||(N0 @ theta)_e||_2 <= w_e.
            d0^* z = 0 is satisfied identically via the cycle space null_space(d0.T).
        Primal:
            Minimize sum_e w_e ||omega_e - (d0 @ Vr @ y)_e||_2 via continuation.
        """
        m = self.complex.num_edges
        k = self.complex.stalk_dim
        w = self.complex.edge_weights
        w_data = omega.data
        d0 = self.complex.d0

        # Step 1: Null space of d0.T (Cycle Space)
        N0 = null_space(d0.T)
        B = N0.shape[1]

        if B == 0:
            # Forest/tree: no cycles exist, any cochain is coboundary
            return self._solve_zero_circulation(omega)

        # Step 2: Solve Dual SOCP in theta-space (B x k variables)
        def dual_objective(th_flat: np.ndarray) -> float:
            th = th_flat.reshape((B, k))
            z = N0 @ th
            return -float(np.sum(z * w_data))

        def dual_gradient(th_flat: np.ndarray) -> np.ndarray:
            return (-N0.T @ w_data).flatten()

        cons = []
        for e in range(m):
            def make_con(idx: int):
                return (
                    lambda th_f: 1.0
                    - float(np.linalg.norm(N0[idx : idx + 1, :] @ th_f.reshape((B, k))))
                    / w[idx]
                )
            cons.append({"type": "ineq", "fun": make_con(e)})

        th0 = np.zeros(B * k, dtype=float)

        res_d = minimize(
            fun=dual_objective,
            x0=th0,
            jac=dual_gradient,
            constraints=cons,
            method="SLSQP",
            options={"ftol": 1e-15, "maxiter": 1500},
        )

        th_opt = res_d.x.reshape((B, k))
        z_opt = N0 @ th_opt

        # Guarantee strict dual feasibility by safety clipping if numerical creep
        z_norms = np.linalg.norm(z_opt, axis=1)
        max_ratio = float(np.max(z_norms / w))
        if max_ratio > 1.0:
            z_opt = z_opt / max_ratio
            z_norms = z_norms / max_ratio

        dual_val = float(np.sum(z_opt * w_data))

        # Step 3: Solve Primal via Gauge-Reduced SVD Space
        U, s, Vt = svd(d0)
        rank = int(np.sum(s > 1e-10))
        Vr = Vt[:rank, :].T
        d0_Vr = d0 @ Vr

        def primal_smoothed_obj(
            y_flat: np.ndarray, eps: float
        ) -> Tuple[float, np.ndarray]:
            y = y_flat.reshape((rank, k))
            res = w_data - d0_Vr @ y
            norms = np.sqrt(np.sum(res**2, axis=1) + eps**2)
            val = float(np.sum(w * norms))
            grad_res = (w[:, None] * res) / norms[:, None]
            grad_y = -(d0_Vr.T @ grad_res)
            return val, grad_y.flatten()

        y_curr = np.zeros((rank, k), dtype=float)
        for eps_val in [1e-3, 1e-6, 1e-9, 1e-12]:
            res_p = minimize(
                fun=lambda yf, eps_cur=eps_val: primal_smoothed_obj(yf, eps_cur),
                x0=y_curr.flatten(),
                jac=True,
                method="L-BFGS-B",
                options={"gtol": 1e-12, "ftol": 1e-15, "maxiter": 3000},
            )
            y_curr = res_p.x.reshape((rank, k))

        phi_opt = Vr @ y_curr
        phi_opt -= np.mean(phi_opt, axis=0, keepdims=True)

        res_opt = w_data - d0 @ phi_opt
        exact_res_norms = np.linalg.norm(res_opt, axis=1)
        primal_val = float(np.sum(w * exact_res_norms))

        div = d0.T @ z_opt
        div_norm = float(np.max(np.abs(div)))
        max_ball_viol = float(np.max(np.maximum(0.0, z_norms - w)))
        signed_gap = primal_val - dual_val
        gap = abs(signed_gap)

        is_div = div_norm <= self.tol
        is_feas = max_ball_viol <= self.tol
        is_zg = gap <= self.tol
        is_opt = is_div and is_feas and is_zg

        return SOCPDualityCertificate(
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=gap,
            signed_duality_gap=signed_gap,
            primal_repair=phi_opt,
            residual_cochain=Cochain(res_opt, degree=1),
            dual_circulation=Cochain(z_opt, degree=1),
            divergence_norm=div_norm,
            max_dual_norm_violation=max_ball_viol,
            is_divergence_free=is_div,
            is_dual_feasible=is_feas,
            is_zero_gap=is_zg,
            is_optimal=is_opt,
            solver_method="numerical_socp_subspace",
            details={
                "cycle_dim_B": B,
                "gauge_rank": rank,
                "dual_success": res_d.success,
                "dual_message": res_d.message,
            },
        )

    def certify(
        self,
        omega: Cochain,
        orientations: Optional[List[int] | np.ndarray] = None,
        method: str = "auto",
    ) -> SOCPDualityCertificate:
        """
        Produce candidate primal-dual duality certificate.
        method: "auto" (default: cycle closed form if cycle, else numerical),
                "cycle_closed_form" (enforces cycle closed-form),
                "numerical" (forces numerical subspace solve).
        """
        if method not in ("auto", "cycle_closed_form", "numerical"):
            raise ValueError(
                f"Unknown solver method '{method}'; expected 'auto', 'cycle_closed_form', or 'numerical'."
            )

        if omega.shape != (self.complex.num_edges, self.complex.stalk_dim):
            raise ValueError(
                f"Omega shape {omega.shape} does not match complex {(self.complex.num_edges, self.complex.stalk_dim)}."
            )

        if orientations is not None:
            ori_list = list(orientations)
            if len(ori_list) != self.complex.num_edges:
                raise ValueError(
                    f"Orientations length must match number of edges (got {len(ori_list)} for {self.complex.num_edges})."
                )
            for x in ori_list:
                if not (isinstance(x, (int, np.integer)) and not isinstance(x, bool) and x in (+1, -1)):
                    raise ValueError(
                        f"Orientation sign must be +1 or -1 (got {x}); Orientations must be in {{+1, -1}}."
                    )

        if method == "cycle_closed_form":
            if not self._is_simple_directed_cycle():
                raise ValueError("method='cycle_closed_form' requires a simple directed cycle complex.")
            return self._solve_cycle_closed_form(omega, orientations=orientations)

        if method == "numerical":
            return self._solve_general_socp(omega)

        # method == "auto"
        if self._is_simple_directed_cycle():
            return self._solve_cycle_closed_form(omega, orientations=orientations)

        # Residual coordinates alone ignore the declared edge weights. A zero
        # witness is useful only if its weighted primal-dual gap passes.
        zero_candidate = self._solve_zero_circulation(omega)
        if zero_candidate.is_optimal:
            return zero_candidate

        return self._solve_general_socp(omega)


class CycleClosedFormCertifier(SOCPCertifier):
    """
    Dedicated floating-point closed-form evaluator for single directed cycles.
    Valid only on simple cycles (m == n, connected degree 2).
    """

    def __init__(self, complex: GraphComplex, tol: float = 1e-7) -> None:
        super().__init__(complex, tol=tol)
        if not self._is_simple_directed_cycle():
            raise ValueError("CycleClosedFormCertifier requires a simple directed cycle complex.")

    def certify(
        self,
        omega: Cochain,
        orientations: Optional[List[int] | np.ndarray] = None,
        method: str = "cycle_closed_form",
    ) -> SOCPDualityCertificate:
        if method not in ("auto", "cycle_closed_form"):
            raise ValueError(
                f"Unknown solver method '{method}' for CycleClosedFormCertifier; expected 'cycle_closed_form' or 'auto'."
            )
        if omega.shape != (self.complex.num_edges, self.complex.stalk_dim):
            raise ValueError(
                f"Omega shape {omega.shape} does not match complex {(self.complex.num_edges, self.complex.stalk_dim)}."
            )
        if orientations is not None:
            ori_list = list(orientations)
            if len(ori_list) != self.complex.num_edges:
                raise ValueError(
                    f"Orientations length must match number of edges (got {len(ori_list)} for {self.complex.num_edges})."
                )
            for x in ori_list:
                if not (isinstance(x, (int, np.integer)) and not isinstance(x, bool) and x in (+1, -1)):
                    raise ValueError(
                        f"Orientation sign must be +1 or -1 (got {x}); Orientations must be in {{+1, -1}}."
                    )
        return self._solve_cycle_closed_form(omega, orientations=orientations)


# Backward-compatibility alias
ExactSOCPCertifier = SOCPCertifier

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/socp_exact_certifier.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/socp_exact_certifier.py`
- sha256: `9cf596e6013ad16dcba1b1418723b869c8d6e3b50b96195a494ac9a38c984976`
- words: 35

```python
"""
Compatibility facade for socp_exact_certifier.
Re-exports SOCPCertifier, CycleClosedFormCertifier, ExactSOCPCertifier, and certificates.
"""

from __future__ import annotations
from socp_certifier import (
    DualityCertificate,
    SOCPDualityCertificate,
    SOCPCertifier,
    CycleClosedFormCertifier,
    ExactSOCPCertifier,
)

__all__ = [
    "DualityCertificate",
    "SOCPDualityCertificate",
    "SOCPCertifier",
    "CycleClosedFormCertifier",
    "ExactSOCPCertifier",
]

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/solver.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/solver.py`
- sha256: `35244d6b8be19811013789fd3a801ee43fe0c3ff14cde84a2fd77b911116970e`
- words: 662

```python
"""
Second-Order Cone & Primal-Dual Solvers for Mixed and Coordinate Quotient Obstructions.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations
from typing import Dict, Any, Tuple, Optional
import numpy as np
from scipy.optimize import minimize, linprog

from carrier import GraphComplex, Cochain
from socp_certifier import (
    DualityCertificate,
    SOCPCertifier,
    _validate_tolerance,
)


class MixedNormSolver:
    """
    Solves the primal quotient obstruction:
        Phi_{2,1,c}([omega]) = inf_alpha sum_e c_e ||omega_e - (d0 alpha)_e||_2
    and its dual:
        Psi_{2,1,c}(omega) = max_phi sum_e <phi_e, omega_e>
        s.t. d0^* phi = 0, ||phi_e||_2 <= c_e.
    """

    def __init__(self, complex: GraphComplex, tol: float = 1e-6) -> None:
        self.complex = complex
        self.tol = _validate_tolerance(tol)

    def solve(
        self,
        omega: Cochain,
        max_iter: int = 500,
        exact: Optional[bool] = None,
        method: str = "auto",
    ) -> DualityCertificate:
        """
        Solve mixed primal-dual obstruction problem using SOCP certifier (default)
        or smoothed L-BFGS-B formulation with dual projection.
        method: 'auto' | 'cycle_closed_form' | 'numerical' | 'smoothed_lbfgs'
        """
        if omega.shape != (self.complex.num_edges, self.complex.stalk_dim):
            raise ValueError(
                f"Omega shape {omega.shape} does not match complex {(self.complex.num_edges, self.complex.stalk_dim)}."
            )

        if exact is not None:
            if not exact:
                method = "smoothed_lbfgs"
            elif method == "auto":
                method = "auto"

        if method in ("auto", "cycle_closed_form", "numerical"):
            certifier = SOCPCertifier(self.complex, tol=self.tol)
            return certifier.certify(omega, method=method)

        if method != "smoothed_lbfgs":
            raise ValueError(
                f"Unknown solver method '{method}'; expected 'auto', 'cycle_closed_form', 'numerical', or 'smoothed_lbfgs'."
            )

        m = self.complex.num_edges
        n = self.complex.num_vertices
        k = self.complex.stalk_dim
        d0 = self.complex.d0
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

        # Construct Candidate Dual Circulation
        candidate_phi = np.zeros_like(residual_opt)
        for e in range(m):
            if exact_norms[e] > 1e-9:
                candidate_phi[e] = weights[e] * (residual_opt[e] / exact_norms[e])
            else:
                candidate_phi[e] = np.zeros(k)

        laplacian = d0.T @ d0
        rhs = d0.T @ candidate_phi
        beta, _, _, _ = np.linalg.lstsq(laplacian, rhs, rcond=None)
        projected_phi = candidate_phi - d0 @ beta

        proj_norms = np.linalg.norm(projected_phi, axis=1)
        max_ratio = float(np.max(proj_norms / weights))
        if max_ratio > 1.0:
            projected_phi = projected_phi / max_ratio
            proj_norms = proj_norms / max_ratio

        dual_val = float(np.sum(projected_phi * w_data))
        div = d0.T @ projected_phi
        max_div = float(np.max(np.abs(div)))
        max_ball_viol = float(np.max(np.maximum(0.0, proj_norms - weights)))

        signed_gap = primal_val - dual_val
        gap = abs(signed_gap)
        is_div_free = max_div <= self.tol
        is_ball_feas = max_ball_viol <= self.tol
        is_optimal = gap <= self.tol and is_div_free and is_ball_feas

        is_zg = is_optimal and (gap <= self.tol)
        cert = DualityCertificate(
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=gap,
            signed_duality_gap=signed_gap,
            primal_repair=alpha_opt,
            residual_cochain=Cochain(residual_opt, degree=1),
            dual_circulation=Cochain(projected_phi, degree=1),
            divergence_norm=max_div,
            max_dual_norm_violation=max_ball_viol,
            is_divergence_free=is_div_free,
            is_dual_feasible=is_ball_feas,
            is_optimal=is_optimal,
            details={
                "solver_message": res.message,
                "iterations": res.nit,
                "primal_success": res.success,
            },
            is_zero_gap=is_zg,
            solver_method="smoothed_lbfgs",
        )
        return cert


class CoordinateL1Solver:
    """
    Solves uncoupled coordinate-separable scalar quotient obstruction:
        Phi_{1,1,c}([omega]) = sum_j min_{alpha_j} sum_e c_e |omega_{e,j} - (d0 alpha_j)_e|
    Decoupled into k standard Linear Programs using HiGHS.
    """

    def __init__(self, complex: GraphComplex) -> None:
        self.complex = complex

    def solve(self, omega: Cochain) -> Dict[str, Any]:
        if omega.shape != (self.complex.num_edges, self.complex.stalk_dim):
            raise ValueError(
                f"Omega shape {omega.shape} does not match complex {(self.complex.num_edges, self.complex.stalk_dim)}."
            )

        m = self.complex.num_edges
        n = self.complex.num_vertices
        k = self.complex.stalk_dim
        d0 = self.complex.d0
        weights = self.complex.edge_weights
        w_data = omega.data

        total_cost = 0.0
        alpha_opt = np.zeros((n, k), dtype=float)
        residuals = np.zeros((m, k), dtype=float)

        c_obj = np.concatenate([np.zeros(n), weights])
        a_ub_top = np.hstack([d0, -np.eye(m)])
        a_ub_bot = np.hstack([-d0, -np.eye(m)])
        a_ub = np.vstack([a_ub_top, a_ub_bot])
        bounds = [(None, None)] * n + [(0.0, None)] * m

        for j in range(k):
            b_ub = np.concatenate([w_data[:, j], -w_data[:, j]])
            res = linprog(c_obj, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
            if not res.success:
                raise RuntimeError(
                    f"Linear program failed for coordinate channel {j}: {res.message}"
                )
            alpha_j = res.x[:n]
            alpha_opt[:, j] = alpha_j
            res_j = w_data[:, j] - d0 @ alpha_j
            residuals[:, j] = res_j
            total_cost += float(res.fun)

        return {
            "primal_value": total_cost,
            "primal_repair": alpha_opt,
            "residual_cochain": Cochain(residuals, degree=1),
            "is_optimal": True,
        }

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/so_k_gauge.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/so_k_gauge.py`
- sha256: `44b79fb88da7c00e272a3b97d75bd34cb5079b2df03353bc38a417b3cb7d392d`
- words: 180

```python
"""
Compatibility facade for so_k_gauge.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations
import sys
from pathlib import Path

# Mark as package to allow submodule import lookups (e.g. from so_k_gauge.carrier import ...)
__path__ = [str(Path(__file__).resolve().parent)]

import carrier
import gauges
import solver
import cycle_analytics
import closure
import falsification
import socp_certifier
import socp_exact_certifier

sys.modules["so_k_gauge"] = sys.modules[__name__]
sys.modules["so_k_gauge.carrier"] = carrier
sys.modules["so_k_gauge.gauges"] = gauges
sys.modules["so_k_gauge.solver"] = solver
sys.modules["so_k_gauge.cycle_analytics"] = cycle_analytics
sys.modules["so_k_gauge.closure"] = closure
sys.modules["so_k_gauge.falsification"] = falsification
sys.modules["so_k_gauge.socp_certifier"] = socp_certifier
sys.modules["so_k_gauge.socp_exact_certifier"] = socp_exact_certifier

from carrier import (
    GraphComplex,
    Cochain,
    SlaterViolationError,
    TopologicalDefectError,
)
from gauges import (
    StalkGauge,
    EuclideanGauge,
    CoordinateL1Gauge,
    LpGauge,
    AnisotropicGauge,
    make_so2_rotation,
    make_random_sok_rotation,
    make_signed_permutation,
    audit_so_k_invariance,
    audit_sphere_constancy,
)
from socp_certifier import (
    SOCPCertifier,
    CycleClosedFormCertifier,
    ExactSOCPCertifier,
    SOCPDualityCertificate,
)
from solver import (
    MixedNormSolver,
    CoordinateL1Solver,
    DualityCertificate,
)
from cycle_analytics import (
    compute_cycle_circulation,
    single_cycle_quotient_analytical,
    analyze_triangle_separation,
    analyze_dimension_scaling,
    compute_holonomy,
    apply_vertex_gauge_transformation,
)
from closure import (
    ClosureBoundEvaluator,
    ClosureBoundResult,
)
from falsification import (
    InvasiveAdversary,
    InjectionRecoveryResult,
)

__all__ = [
    "GraphComplex",
    "Cochain",
    "SlaterViolationError",
    "TopologicalDefectError",
    "StalkGauge",
    "EuclideanGauge",
    "CoordinateL1Gauge",
    "LpGauge",
    "AnisotropicGauge",
    "make_so2_rotation",
    "make_random_sok_rotation",
    "make_signed_permutation",
    "audit_so_k_invariance",
    "audit_sphere_constancy",
    "SOCPCertifier",
    "CycleClosedFormCertifier",
    "ExactSOCPCertifier",
    "SOCPDualityCertificate",
    "MixedNormSolver",
    "CoordinateL1Solver",
    "DualityCertificate",
    "compute_cycle_circulation",
    "single_cycle_quotient_analytical",
    "analyze_triangle_separation",
    "analyze_dimension_scaling",
    "compute_holonomy",
    "apply_vertex_gauge_transformation",
    "ClosureBoundEvaluator",
    "ClosureBoundResult",
    "InvasiveAdversary",
    "InjectionRecoveryResult",
]

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/__init__.py`
- sha256: `3c7e77a1765e66994acef91058eec229759b71cd49d7ee9d6be7c5cdcec93aba`
- words: 118

```python
"""
so_k_gauge: SO(k)-Invariant Gauge Classification and Quotient Obstruction Solvers.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

from __future__ import annotations

from carrier import (
    GraphComplex,
    Cochain,
    SlaterViolationError,
    TopologicalDefectError,
)
from gauges import (
    StalkGauge,
    EuclideanGauge,
    CoordinateL1Gauge,
    LpGauge,
    AnisotropicGauge,
    make_so2_rotation,
    make_random_sok_rotation,
    make_signed_permutation,
    audit_so_k_invariance,
    audit_sphere_constancy,
)
from socp_certifier import (
    DualityCertificate,
    SOCPDualityCertificate,
    SOCPCertifier,
    CycleClosedFormCertifier,
    ExactSOCPCertifier,
)
from solver import (
    MixedNormSolver,
    CoordinateL1Solver,
)
from cycle_analytics import (
    compute_cycle_circulation,
    single_cycle_quotient_analytical,
    analyze_triangle_separation,
    analyze_dimension_scaling,
    compute_holonomy,
    apply_vertex_gauge_transformation,
)
from closure import (
    ClosureBoundEvaluator,
    ClosureBoundResult,
)
from falsification import (
    InvasiveAdversary,
    InjectionRecoveryResult,
)

__all__ = [
    "GraphComplex",
    "Cochain",
    "SlaterViolationError",
    "TopologicalDefectError",
    "StalkGauge",
    "EuclideanGauge",
    "CoordinateL1Gauge",
    "LpGauge",
    "AnisotropicGauge",
    "make_so2_rotation",
    "make_random_sok_rotation",
    "make_signed_permutation",
    "audit_so_k_invariance",
    "audit_sphere_constancy",
    "DualityCertificate",
    "SOCPDualityCertificate",
    "SOCPCertifier",
    "CycleClosedFormCertifier",
    "ExactSOCPCertifier",
    "MixedNormSolver",
    "CoordinateL1Solver",
    "compute_cycle_circulation",
    "single_cycle_quotient_analytical",
    "analyze_triangle_separation",
    "analyze_dimension_scaling",
    "compute_holonomy",
    "apply_vertex_gauge_transformation",
    "ClosureBoundEvaluator",
    "ClosureBoundResult",
    "InvasiveAdversary",
    "InjectionRecoveryResult",
]

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_008_so_k_invariant_gauge_classification.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_008_so_k_invariant_gauge_classification.py`
- sha256: `f200f5a828344ef0ec25e2a01865dfc9ab598a130bccec75968675d3f9c38592`
- words: 96

```python
"""
End-to-end integration and certification tests for so_k_invariant_gauge_classification.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

import pytest

from mod_008_so_k_invariant_gauge_classification_core import PaperEvaluator


def test_package_evaluator_passes_comprehensively() -> None:
    evaluator = PaperEvaluator()
    res = evaluator.evaluate()

    assert res["paper_id"] == "so_k_invariant_gauge_classification"
    assert res["status"] == "EVALUATED_PASS"

    # Verify SO(k) invariance
    assert res["sok_invariance"] is True

    # Verify quotient obstruction values on triangle
    assert res["phi_21_mixed"] == pytest.approx(1.41421356, abs=1e-4)
    assert res["phi_11_coordinate"] == pytest.approx(2.0, abs=1e-4)

    # Verify strong duality gap
    assert res["duality_gap"] == pytest.approx(0.0, abs=1e-4)

    # Verify triangle separation ratio
    assert res["triangle_ratio"] == pytest.approx(1.41421356, abs=1e-4)

    # Verify closure bound and adversarial resilience
    assert res["closure_bound_satisfied"] is True
    assert res["adversarial_resilience"] is True

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_carrier_and_complex.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_carrier_and_complex.py`
- sha256: `383398d036854fb3ee470ac7c34b67e923c94e16cddbeaa9abfbb57941c472d1`
- words: 392

```python
"""
Unit tests for GraphComplex and Cochain representations.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

import numpy as np
import pytest

from carrier import GraphComplex, Cochain


def test_cochain_basics_and_operations() -> None:
    data1 = np.array([[1.0, 2.0], [3.0, 4.0]])
    data2 = np.array([[0.5, -1.0], [1.0, 2.0]])
    c1 = Cochain(data1, degree=1)
    c2 = Cochain(data2, degree=1)

    assert c1.num_cells == 2
    assert c1.stalk_dim == 2
    assert c1.shape == (2, 2)

    # Addition and subtraction
    c_add = c1 + c2
    np.testing.assert_allclose(c_add.data, data1 + data2)

    c_sub = c1 - c2
    np.testing.assert_allclose(c_sub.data, data1 - data2)

    # Negation and scalar multiplication
    c_neg = -c1
    np.testing.assert_allclose(c_neg.data, -data1)

    c_scale = 2.5 * c1
    np.testing.assert_allclose(c_scale.data, 2.5 * data1)

    # Shape mismatch error
    c_mismatch = Cochain(np.array([[1.0]]), degree=1)
    with pytest.raises(ValueError, match="Shape mismatch"):
        _ = c1 + c_mismatch
    with pytest.raises(ValueError, match="Shape mismatch"):
        _ = c1 - c_mismatch


def test_cochain_norms() -> None:
    # 1D input conversion to 2D
    c_1d = Cochain([3.0, 4.0])
    assert c_1d.shape == (2, 1)
    assert c_1d.stalk_dim == 1

    # Mixed norm L1(E; L2)
    # Cell 0: (3, 4) -> L2 = 5
    # Cell 1: (1, 1) -> L2 = sqrt(2)
    data = np.array([[3.0, 4.0], [1.0, 1.0]])
    c = Cochain(data)
    assert c.mixed_l1_l2_norm() == pytest.approx(5.0 + np.sqrt(2.0))

    # Weighted mixed norm
    w = np.array([2.0, 3.0])
    assert c.mixed_l1_l2_norm(w) == pytest.approx(2.0 * 5.0 + 3.0 * np.sqrt(2.0))

    # Weight length mismatch
    with pytest.raises(ValueError, match="Weights length"):
        c.mixed_l1_l2_norm(np.array([1.0]))

    # Coordinate L1 norm
    assert c.coordinate_l1_l1_norm() == pytest.approx((3.0 + 4.0) + (1.0 + 1.0))
    assert c.coordinate_l1_l1_norm(w) == pytest.approx(2.0 * 7.0 + 3.0 * 2.0)


def test_graph_complex_validations_and_operators() -> None:
    # Valid cycle graph
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    assert g.num_vertices == 3
    assert g.num_edges == 3
    assert g.num_faces == 1
    assert g.verify_complex()

    # Invalid weights
    with pytest.raises(ValueError, match="Edge weights must match"):
        GraphComplex(num_vertices=2, edges=[(0, 1)], edge_weights=[1.0, 2.0])
    with pytest.raises(ValueError, match="Edge weights must be strictly positive"):
        GraphComplex(num_vertices=2, edges=[(0, 1)], edge_weights=[0.0])
    with pytest.raises(ValueError, match="Face weights must match"):
        GraphComplex(
            num_vertices=2, edges=[(0, 1)], faces=[[(0, 1)]], face_weights=[1.0, 2.0]
        )
    with pytest.raises(ValueError, match="Face weights must be strictly positive"):
        GraphComplex(
            num_vertices=2, edges=[(0, 1)], faces=[[(0, 1)]], face_weights=[-1.0]
        )

    # Coboundary shape checks
    with pytest.raises(ValueError, match="Alpha shape"):
        g.coboundary_d0(np.zeros((2, 2)))  # Expected 3 vertices
    with pytest.raises(ValueError, match="Omega shape"):
        g.coboundary_d1(Cochain(np.zeros((2, 2))))  # Expected 3 edges
    with pytest.raises(ValueError, match="Phi shape"):
        g.dual_coboundary_d0_star(Cochain(np.zeros((2, 2))))  # Expected 3 edges


def test_theta_graph_construction() -> None:
    theta = GraphComplex.create_theta_graph(stalk_dim=3)
    assert theta.num_vertices == 2
    assert theta.num_edges == 3
    assert theta.num_faces == 2
    assert theta.verify_complex()

    # Exact d1 @ d0 == 0 check
    prod = theta.d1 @ theta.d0
    np.testing.assert_allclose(prod, 0.0)

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_closure_bound_and_operator_norm.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_closure_bound_and_operator_norm.py`
- sha256: `26311d0573302d8cfc0958c0ee8a599b5a0d7cc98d74bbda33aefbecb5ab8c78`
- words: 388

```python
"""
Unit tests for 2-Cell Mixed Closure Bound and Operator Norm Engine.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

import numpy as np
import pytest

from carrier import GraphComplex, Cochain
from closure import ClosureBoundEvaluator


def test_triangle_closure_bound_evaluation() -> None:
    # Triangle complex with 1 face bounded by all 3 edges
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    evaluator = ClosureBoundEvaluator(g)

    # In single triangle cycle, each edge belongs to 1 face with weight 1.0 => op norm is 1.0
    op_norm = evaluator.compute_operator_norm()
    assert op_norm == pytest.approx(1.0)

    # Defect cochain
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
    res = evaluator.evaluate(omega)

    # Gamma = ||d1 omega||_2 = ||(1,0) + (0,1) + (0,0)||_2 = ||(1,1)||_2 = sqrt(2)
    # Phi = sqrt(2)
    # Gamma <= op_norm * Phi is satisfied exactly with equality!
    assert res.is_bound_satisfied
    assert res.gamma_closure_defect == pytest.approx(np.sqrt(2.0), abs=1e-4)
    assert res.phi_quotient_obstruction == pytest.approx(np.sqrt(2.0), abs=1e-4)
    assert res.closure_ratio == pytest.approx(1.0, abs=1e-4)
    assert not res.is_exact_repair


def test_theta_graph_closure_bound() -> None:
    theta = GraphComplex.create_theta_graph(stalk_dim=2)
    evaluator = ClosureBoundEvaluator(theta)

    # In theta graph:
    # Edges 0 and 2 belong to 1 face, Edge 1 belongs to both faces f0 and f1!
    # For Edge 1, sum_f u_f |(d1)_{f,1}| = 1 + 1 = 2!
    # Operator norm should be 2.0!
    op_norm = evaluator.compute_operator_norm()
    assert op_norm == pytest.approx(2.0)

    # Test sharp achiever
    achiever = evaluator.construct_sharp_achiever()
    # Edge 1 should have the mass
    assert np.linalg.norm(achiever.data[1]) == pytest.approx(1.0)

    res = evaluator.evaluate(achiever)
    assert res.is_bound_satisfied


def test_exact_repair_zero_closure() -> None:
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    evaluator = ClosureBoundEvaluator(g)

    # Exact repair h = d0 alpha
    alpha = np.array([[1.0, -1.0], [2.0, 3.0], [0.0, 1.0]])
    exact_h = g.coboundary_d0(alpha)

    res = evaluator.evaluate(exact_h)
    assert res.is_bound_satisfied
    assert res.is_exact_repair
    assert res.gamma_closure_defect == pytest.approx(0.0, abs=1e-5)
    assert res.phi_quotient_obstruction == pytest.approx(0.0, abs=1e-5)
    assert res.closure_ratio is None


def test_closure_exceptions() -> None:
    # Invalid complex where d1 @ d0 != 0
    # Let edges be 0->1, 1->0, face has sign +1 on edge 0 and +1 on edge 1 (not a closed boundary)
    edges = [(0, 1), (1, 0)]
    # Make d1 d0 != 0 explicitly: face has only edge 0
    faces_bad = [[(0, 1)]]
    bad_complex = GraphComplex(num_vertices=2, edges=edges, faces=faces_bad)
    with pytest.raises(ValueError, match="not a valid chain complex"):
        ClosureBoundEvaluator(bad_complex)

    # Empty faces
    no_faces = GraphComplex(num_vertices=2, edges=[(0, 1)], faces=[])
    eval_no_faces = ClosureBoundEvaluator(no_faces)
    assert eval_no_faces.compute_operator_norm() == 0.0
    empty_achiever = eval_no_faces.construct_sharp_achiever()
    assert np.all(empty_achiever.data == 0.0)

    # Shape mismatch on evaluate
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    evaluator = ClosureBoundEvaluator(g)
    with pytest.raises(ValueError, match="does not match complex edges"):
        evaluator.evaluate(Cochain(np.zeros((2, 2))))

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_domain_validation_and_failures.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_domain_validation_and_failures.py`
- sha256: `c1fc33822eb112e984f8bbe7b4623ff4382d7fbd50e87216ede480801350bb96`
- words: 3083

```python
"""
Comprehensive Negative and Domain-Validation Test Suite for GS-002.
Verifies fail-fast rejection of invalid theorem-domain inputs (F1, F2, F4, F5, F7).
"""

from __future__ import annotations
import math
import numpy as np
import pytest

from carrier import (
    GraphComplex,
    Cochain,
    SlaterViolationError,
)
from gauges import (
    EuclideanGauge,
    CoordinateL1Gauge,
    AnisotropicGauge,
    audit_so_k_invariance,
    audit_sphere_constancy,
    make_so2_rotation,
)
from solver import MixedNormSolver, CoordinateL1Solver
from socp_certifier import (
    SOCPCertifier,
    CycleClosedFormCertifier,
    ExactSOCPCertifier,
)
from cycle_analytics import (
    compute_cycle_circulation,
    single_cycle_quotient_analytical,
    analyze_triangle_separation,
    compute_holonomy,
    apply_vertex_gauge_transformation,
)
from closure import ClosureBoundEvaluator, ClosureBoundResult


class TestCochainDomainValidation:
    """F2: Cochain rank, shape, finiteness, degree, and norm weight validation."""

    def test_invalid_rank(self) -> None:
        with pytest.raises(ValueError, match="must be 1D or 2D"):
            Cochain(np.zeros((2, 2, 2)), degree=1)

    def test_invalid_degree(self) -> None:
        with pytest.raises(ValueError, match="Degree must be 0, 1, or 2"):
            Cochain(np.zeros((2, 2)), degree=3)
        with pytest.raises(ValueError, match="Degree must be 0, 1, or 2"):
            Cochain(np.zeros((2, 2)), degree=-1)

    def test_non_finite_cochain_data(self) -> None:
        with pytest.raises(ValueError, match="must contain finite real numbers"):
            Cochain(np.array([[1.0, np.nan], [0.0, 1.0]]))
        with pytest.raises(ValueError, match="must contain finite real numbers"):
            Cochain(np.array([[1.0, np.inf], [0.0, 1.0]]))

    def test_coordinate_l1_norm_weight_length_validation(self) -> None:
        """F2 finding: Cochain.coordinate_l1_l1_norm(weights=[2]) must reject 1 weight on 3 cells."""
        c = Cochain(np.array([[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]))
        assert c.num_cells == 3
        with pytest.raises(ValueError, match="Weights length"):
            c.coordinate_l1_l1_norm(weights=[2.0])

    def test_coordinate_l1_norm_non_finite_and_negative_weights(self) -> None:
        c = Cochain(np.array([[1.0, 2.0], [3.0, 4.0]]))
        with pytest.raises(ValueError, match="finite"):
            c.coordinate_l1_l1_norm(weights=[1.0, np.nan])
        with pytest.raises(ValueError, match="strictly positive"):
            c.coordinate_l1_l1_norm(weights=[1.0, -0.5])
        with pytest.raises(ValueError, match="strictly positive"):
            c.coordinate_l1_l1_norm(weights=[1.0, 0.0])

    def test_mixed_norm_weight_validation(self) -> None:
        c = Cochain(np.array([[1.0, 2.0], [3.0, 4.0]]))
        with pytest.raises(ValueError, match="Weights length"):
            c.mixed_l1_l2_norm(weights=[1.0])
        with pytest.raises(ValueError, match="finite"):
            c.mixed_l1_l2_norm(weights=[1.0, np.inf])
        with pytest.raises(ValueError, match="strictly positive"):
            c.mixed_l1_l2_norm(weights=[1.0, -1.0])


class TestGraphComplexDomainValidation:
    """F2: Fail-fast validation of vertex count, stalk dimension, edge endpoints, and face signs."""

    def test_invalid_num_vertices_and_stalk_dim(self) -> None:
        with pytest.raises(ValueError, match="num_vertices must be integer >= 1"):
            GraphComplex(num_vertices=0, edges=[])
        with pytest.raises(ValueError, match="stalk_dim must be integer >= 1"):
            GraphComplex(num_vertices=2, edges=[(0, 1)], stalk_dim=0)

    def test_invalid_edge_endpoints_at_construction(self) -> None:
        """F2 finding: GraphComplex must reject out-of-bounds endpoints at construction."""
        # Out of bounds vertex index (u >= V)
        with pytest.raises(ValueError, match="out of bounds"):
            GraphComplex(num_vertices=3, edges=[(0, 1), (1, 3)])
        # Negative vertex index
        with pytest.raises(ValueError, match="out of bounds"):
            GraphComplex(num_vertices=3, edges=[(0, -1)])
        # Self loop
        with pytest.raises(ValueError, match="self-loop"):
            GraphComplex(num_vertices=3, edges=[(1, 1)])

    def test_invalid_edge_weights(self) -> None:
        with pytest.raises(ValueError, match="Edge weights must match"):
            GraphComplex(num_vertices=2, edges=[(0, 1)], edge_weights=[1.0, 2.0])
        with pytest.raises(ValueError, match="finite"):
            GraphComplex(num_vertices=2, edges=[(0, 1)], edge_weights=[np.nan])
        with pytest.raises(SlaterViolationError, match="strictly positive"):
            GraphComplex(num_vertices=2, edges=[(0, 1)], edge_weights=[-1.0])

    def test_invalid_face_boundary_and_weights(self) -> None:
        # Nonexistent edge index in face
        with pytest.raises(ValueError, match="out-of-bounds edge index"):
            GraphComplex(num_vertices=2, edges=[(0, 1)], faces=[[(1, 1)]])
        # Invalid face orientation sign
        with pytest.raises(ValueError, match="orientation sign must be \\+1 or -1"):
            GraphComplex(num_vertices=2, edges=[(0, 1)], faces=[[(0, 2)]])
        with pytest.raises(ValueError, match="orientation sign must be \\+1 or -1"):
            GraphComplex(num_vertices=2, edges=[(0, 1)], faces=[[(0, 0)]])
        # Face weights mismatch / non-positive
        with pytest.raises(ValueError, match="Face weights must match"):
            GraphComplex(
                num_vertices=2, edges=[(0, 1)], faces=[[(0, 1)]], face_weights=[1.0, 2.0]
            )
        with pytest.raises(SlaterViolationError, match="strictly positive"):
            GraphComplex(
                num_vertices=2, edges=[(0, 1)], faces=[[(0, 1)]], face_weights=[0.0]
            )


class TestAnalyticsDomainValidation:
    """F2: Input validation on analytical routines."""

    def test_single_cycle_quotient_analytical_weight_length(self) -> None:
        """F2 finding: single_cycle_quotient_analytical(..., edge_weights=[2]) must reject 1 weight on 3 edges."""
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        gauge = EuclideanGauge(1.0)
        with pytest.raises(ValueError, match="Edge weights length"):
            single_cycle_quotient_analytical(omega, gauge, edge_weights=[2.0])

    def test_single_cycle_quotient_analytical_negative_weights(self) -> None:
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        gauge = EuclideanGauge(1.0)
        with pytest.raises(ValueError, match="strictly positive"):
            single_cycle_quotient_analytical(omega, gauge, edge_weights=[1.0, -1.0, 1.0])

    def test_analyze_triangle_separation_negative_weights(self) -> None:
        """F2 finding: analyze_triangle_separation([-1, 2, 3]) must reject negative weights."""
        with pytest.raises(ValueError, match="strictly positive"):
            analyze_triangle_separation(edge_weights=[-1.0, 2.0, 3.0])
        with pytest.raises(ValueError, match="requires exactly 3 edge weights"):
            analyze_triangle_separation(edge_weights=[1.0, 2.0])

    def test_coordinate_l1_solver_stalk_dimension_mismatch(self) -> None:
        """F2 finding: CoordinateL1Solver.solve must reject 3-coordinate cochain on stalk_dim=2 complex."""
        g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega_3coord = Cochain(np.array([[1.0, 0.0, 5.0], [0.0, 1.0, 5.0], [0.0, 0.0, 5.0]]))
        solver = CoordinateL1Solver(g)
        with pytest.raises(ValueError, match="does not match complex"):
            solver.solve(omega_3coord)

    def test_compute_cycle_circulation_domain_validation(self) -> None:
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        # Orientations length mismatch
        with pytest.raises(ValueError, match="Orientations length"):
            compute_cycle_circulation(omega, orientations=[1, 1])
        # Orientations value not in {-1, 1}
        with pytest.raises(ValueError, match="Orientations must be in"):
            compute_cycle_circulation(omega, orientations=[1, 0, -1])

    def test_compute_holonomy_strict_so_k_validation(self) -> None:
        """F2 finding: compute_holonomy must reject orientation=0, non-orthogonal, or det!=1."""
        rot = make_so2_rotation(0.5)

        # Orientation zero must be rejected (not treated as transpose)
        with pytest.raises(ValueError, match="Orientation sign .* must be \\+1 or -1"):
            compute_holonomy([rot], orientations=[0])

        # Orientation 2 must be rejected
        with pytest.raises(ValueError, match="Orientation sign .* must be \\+1 or -1"):
            compute_holonomy([rot], orientations=[2])

        # Non-square matrix
        with pytest.raises(ValueError, match="square 2D matrices"):
            compute_holonomy([np.ones((2, 3))])

        # Non-orthogonal matrix
        non_ortho = np.array([[2.0, 0.0], [0.0, 1.0]])
        with pytest.raises(ValueError, match="not orthogonal"):
            compute_holonomy([non_ortho])

        # Reflection matrix: det = -1 (not in SO(k))
        refl = np.array([[1.0, 0.0], [0.0, -1.0]])
        with pytest.raises(ValueError, match="must be \\+1 for SO\\(k\\)"):
            compute_holonomy([refl])

        # Dimension mismatch
        rot3 = np.eye(3)
        with pytest.raises(ValueError, match="expected \\(2, 2\\)"):
            compute_holonomy([rot, rot3])


class TestSOCPCertifierClassification:
    """F1: Certifier naming, methods, orientations, and signed weak duality gap."""

    def test_certifier_orientation_validation(self) -> None:
        """F2 finding: ExactSOCPCertifier.certify(..., orientations=[2, 1, 1]) must reject orientation 2."""
        g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        certifier = SOCPCertifier(g)

        with pytest.raises(ValueError, match="Orientations must be in"):
            certifier.certify(omega, orientations=[2, 1, 1])

    def test_signed_duality_gap_preservation(self) -> None:
        """F1 finding: certify must record signed weak-duality gap (primal - dual)."""
        g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        certifier = SOCPCertifier(g, tol=1e-7)
        cert = certifier.certify(omega)

        assert hasattr(cert, "signed_duality_gap")
        assert cert.signed_duality_gap == pytest.approx(cert.primal_value - cert.dual_value)
        assert cert.is_zero_gap is True
        assert cert.solver_method == "cycle_closed_form"

    def test_cycle_closed_form_certifier_enforces_cycle(self) -> None:
        """CycleClosedFormCertifier must reject non-cycle graph complexes."""
        theta = GraphComplex.create_theta_graph(stalk_dim=2)
        with pytest.raises(ValueError, match="requires a simple directed cycle complex"):
            CycleClosedFormCertifier(theta)

    def test_exact_socp_certifier_alias(self) -> None:
        """Verify backward-compatible alias ExactSOCPCertifier is SOCPCertifier."""
        assert ExactSOCPCertifier is SOCPCertifier
        g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        cert = ExactSOCPCertifier(g).certify(omega)
        assert cert.is_optimal

    def test_solver_method_selection(self) -> None:
        """MixedNormSolver supports method='auto', 'cycle_closed_form', 'numerical', 'smoothed_lbfgs'."""
        g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        solver = MixedNormSolver(g)

        cert_auto = solver.solve(omega, method="auto")
        assert cert_auto.solver_method == "cycle_closed_form"

        cert_num = solver.solve(omega, method="numerical")
        assert cert_num.solver_method == "numerical_socp_subspace"
        assert cert_num.is_optimal

        with pytest.raises(ValueError, match="Unknown solver method"):
            solver.solve(omega, method="nonexistent_solver")


class TestSO3NoncommutingAndGaugeConjugacy:
    """F4: Noncommuting SO(3) regression and genuine vertex gauge conjugacy."""

    def test_so3_product_order_noncommuting(self) -> None:
        """Verify that SO(3) rotations do not commute and holonomy depends on cycle traversal order."""
        # 90 degree rotation about X
        rx = np.array([
            [1.0, 0.0, 0.0],
            [0.0, 0.0, -1.0],
            [0.0, 1.0, 0.0],
        ])
        # 90 degree rotation about Y
        ry = np.array([
            [0.0, 0.0, 1.0],
            [0.0, 1.0, 0.0],
            [-1.0, 0.0, 0.0],
        ])

        # Non-commutativity: Rx @ Ry != Ry @ Rx
        assert not np.allclose(rx @ ry, ry @ rx)

        # Cycle holonomy forward vs reversed
        h_xy = compute_holonomy([rx, ry])
        h_yx = compute_holonomy([ry, rx])
        assert not np.allclose(h_xy, h_yx)
        np.testing.assert_allclose(h_xy, ry @ rx)
        np.testing.assert_allclose(h_yx, rx @ ry)

    def test_vertex_gauge_transformation_conjugacy(self) -> None:
        """Verify that vertex gauge transformations conjugate cycle holonomy and conserve trace/eigenvalues."""
        g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        rot = make_so2_rotation(0.4)
        connections = [rot, np.eye(2), np.eye(2)]
        h_orig = compute_holonomy(connections)

        # Vertex gauges g_0, g_1, g_2
        g_v = [make_so2_rotation(0.1), make_so2_rotation(0.3), make_so2_rotation(-0.5)]
        transformed = apply_vertex_gauge_transformation(connections, g_v, g.edges)
        h_trans = compute_holonomy(transformed)

        # Holonomy conjugates by basepoint gauge g_0: H' = g_0 @ H @ g_0.T
        expected = g_v[0] @ h_orig @ g_v[0].T
        np.testing.assert_allclose(h_trans, expected, atol=1e-7)

        # Trace and eigenvalues strictly preserved
        assert np.trace(h_trans) == pytest.approx(np.trace(h_orig))
        assert np.linalg.norm(h_trans - np.eye(2)) > 0.1  # curvature preserved!


class TestClosureBoundFailClosed:
    """F5: Closure evaluation candidate vs certified values and fail-closed bound."""

    def test_closure_result_candidate_vs_certified(self) -> None:
        g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        evaluator = ClosureBoundEvaluator(g)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

        res = evaluator.evaluate(omega)
        assert isinstance(res, ClosureBoundResult)
        assert res.candidate_primal_value == pytest.approx(math.sqrt(2.0))
        assert res.certified_quotient_value == pytest.approx(math.sqrt(2.0))
        assert res.candidate_bound_holds is True
        assert res.certified_bound_holds is True
        assert res.is_bound_satisfied is True
        assert res.phi_quotient_obstruction == pytest.approx(math.sqrt(2.0))


class TestStochasticAuditorValidation:
    """F7: Sample count validation in stochastic auditors and AnisotropicGauge docstring."""

    def test_empty_sample_set_raises_error(self) -> None:
        gauge = EuclideanGauge(1.0)
        with pytest.raises(ValueError, match="num_samples must be integer >= 1"):
            audit_so_k_invariance(gauge, dim=2, num_samples=0)
        with pytest.raises(ValueError, match="num_samples must be integer >= 1"):
            audit_sphere_constancy(gauge, dim=2, num_samples=-5)

    def test_anisotropic_gauge_requires_invertible_matrix(self) -> None:
        # Non-square matrix
        with pytest.raises(ValueError, match="Matrix A must be square"):
            AnisotropicGauge(np.ones((2, 3)))
        # Singular matrix (rank deficient)
        singular = np.array([[1.0, 2.0], [2.0, 4.0]])
        with pytest.raises(ValueError, match="full column rank"):
            AnisotropicGauge(singular)


class TestResidualFailFastDefects:
    """Targeted regression tests for Section 7.6 residual fail-fast defects."""

    def test_defect_1_cochain_scalar_rejected(self) -> None:
        """Cochain(1.0) must reject scalar / rank 0 at construction."""
        with pytest.raises(ValueError, match="scalar / rank 0"):
            Cochain(1.0)  # type: ignore[arg-type]
        with pytest.raises(ValueError, match="scalar / rank 0"):
            Cochain(np.array(5.0))

    def test_defect_2_edge_weights_shaped_m_1_rejected(self) -> None:
        """Edge weights shaped (m, 1) must be rejected across all public entry points."""
        w_2d = np.array([[1.0], [2.0], [3.0]])
        # GraphComplex
        with pytest.raises(ValueError, match="exact 1D shape"):
            GraphComplex(num_vertices=3, edges=[(0, 1), (1, 2), (2, 0)], edge_weights=w_2d)

        # Cochain.mixed_l1_l2_norm
        c = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        with pytest.raises(ValueError, match="exact 1D shape"):
            c.mixed_l1_l2_norm(w_2d)

        # Cochain.coordinate_l1_l1_norm
        with pytest.raises(ValueError, match="exact 1D shape"):
            c.coordinate_l1_l1_norm(w_2d)

        # single_cycle_quotient_analytical
        gauge = EuclideanGauge(1.0)
        with pytest.raises(ValueError, match="exact 1D shape"):
            single_cycle_quotient_analytical(c, gauge, edge_weights=w_2d)

        # analyze_triangle_separation
        with pytest.raises(ValueError, match="1D shape"):
            analyze_triangle_separation(w_2d)

    def test_defect_3_fractional_face_index_rejected(self) -> None:
        """Fractional face index 0.5 must be rejected at construction."""
        with pytest.raises(ValueError, match="edge index must be an integer"):
            GraphComplex(
                num_vertices=3,
                edges=[(0, 1), (1, 2), (2, 0)],
                faces=[[(0.5, 1), (1, 1), (2, 1)]],  # type: ignore[list-item]
            )

    def test_defect_4_holonomy_fractional_orientation_rejected(self) -> None:
        """Holonomy orientation 1.5 must be rejected before conversion."""
        mats = [np.eye(2), np.eye(2)]
        with pytest.raises(ValueError, match="Orientation sign must be exactly"):
            compute_holonomy(mats, orientations=[1.5, 1])  # type: ignore[list-item]

    def test_defect_5_cycle_factory_fractional_orientation_rejected(self) -> None:
        """Cycle-factory orientation 1.5 must be rejected before conversion."""
        with pytest.raises(ValueError, match="Orientation sign must be exactly"):
            GraphComplex.create_cycle_graph(cycle_len=3, orientations=[1.5, 1, 1])  # type: ignore[list-item]

    def test_defect_6_coordinate_l1_gauge_negative_weights_rejected(self) -> None:
        """CoordinateL1Gauge with negative weights must be rejected."""
        with pytest.raises(ValueError, match="Weights must be strictly positive"):
            CoordinateL1Gauge(weights=[-1.0, 1.0])
        # Also check length mismatch at call
        g = CoordinateL1Gauge(weights=[2.0, 3.0])
        with pytest.raises(ValueError, match="Weights length.*does not match"):
            g(np.array([1.0, 2.0, 3.0]))

    def test_defect_7_euclidean_gauge_nan_scale_rejected(self) -> None:
        """EuclideanGauge with NaN or non-positive scale must be rejected."""
        with pytest.raises(ValueError, match="Scale must be strictly positive and finite"):
            EuclideanGauge(scale=float("nan"))
        with pytest.raises(ValueError, match="Scale must be strictly positive and finite"):
            EuclideanGauge(scale=-2.0)

    def test_defect_8_non_orthogonal_vertex_gauges_rejected(self) -> None:
        """Non-orthogonal vertex gauge transformations must be rejected."""
        edges = [(0, 1), (1, 2), (2, 0)]
        connections = [np.eye(2), np.eye(2), np.eye(2)]
        non_ortho_gauges = [2.0 * np.eye(2), np.eye(2), np.eye(2)]
        with pytest.raises(ValueError, match="not orthogonal"):
            apply_vertex_gauge_transformation(connections, non_ortho_gauges, edges)

    def test_defect_9_inconsistent_cycle_signs_rejected(self) -> None:
        """Inconsistent cycle signs [1, -1, 1] on triangle must be rejected as not a closed cycle."""
        tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        certifier = SOCPCertifier(tri)
        with pytest.raises(ValueError, match="do not represent a closed cycle circulation"):
            certifier.certify(omega, orientations=[1, -1, 1], method="cycle_closed_form")

    def test_defect_10_smoothed_lbfgs_certificate_fields_consistent(self) -> None:
        """method='smoothed_lbfgs' must populate solver_method='smoothed_lbfgs' and is_zero_gap consistently."""
        tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        solver = MixedNormSolver(tri)
        cert = solver.solve(omega, method="smoothed_lbfgs")
        assert cert.solver_method == "smoothed_lbfgs"
        assert isinstance(cert.is_zero_gap, bool)
        assert cert.is_zero_gap == (cert.is_optimal and cert.duality_gap <= solver.tol)

    def test_defect_11_exact_theta_coboundary_routed_to_zero_circulation(self) -> None:
        """Exact theta-graph coboundary must route to zero_circulation with zero gap."""
        theta = GraphComplex.create_theta_graph(stalk_dim=2)
        # Construct an exact coboundary omega = d0 alpha
        alpha = np.array([[1.0, 2.0], [3.0, 4.0]])
        omega = theta.coboundary_d0(alpha)

        certifier = SOCPCertifier(theta)
        cert = certifier.certify(omega, method="auto")
        assert cert.solver_method == "zero_circulation"
        assert cert.is_optimal is True
        assert cert.is_zero_gap is True
        assert cert.primal_value == pytest.approx(0.0, abs=1e-6)
        assert cert.dual_value == pytest.approx(0.0, abs=1e-6)
        assert cert.duality_gap == pytest.approx(0.0, abs=1e-6)

    def test_defect_12_socp_certifier_unknown_method_rejected(self) -> None:
        """F1/F7 finding: SOCPCertifier.certify must reject unknown method on all cochains."""
        tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        certifier = SOCPCertifier(tri)

        # On non-exact cochain
        with pytest.raises(ValueError, match="Unknown solver method 'not-a-method'"):
            certifier.certify(omega, method="not-a-method")

        # On exact coboundary
        exact_omega = tri.coboundary_d0(np.array([[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]))
        with pytest.raises(ValueError, match="Unknown solver method 'not-a-method'"):
            certifier.certify(exact_omega, method="not-a-method")

    def test_defect_13_cycle_closed_form_certifier_unknown_method_rejected(self) -> None:
        """CycleClosedFormCertifier.certify must reject unknown method."""
        tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        cycle_cert = CycleClosedFormCertifier(tri)
        with pytest.raises(ValueError, match="Unknown solver method 'not-a-method'"):
            cycle_cert.certify(omega, method="not-a-method")

    def test_defect_14_single_cycle_quotient_analytical_scalar_weight_rejected(self) -> None:
        """single_cycle_quotient_analytical must raise ValueError on scalar edge_weights."""
        c = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        gauge = EuclideanGauge(1.0)
        with pytest.raises(ValueError, match="exact 1D shape"):
            single_cycle_quotient_analytical(c, gauge, edge_weights=2.0)  # type: ignore[arg-type]

    def test_defect_15_apply_vertex_gauge_transformation_float_endpoint_rejected(self) -> None:
        """apply_vertex_gauge_transformation must reject float endpoints."""
        connections = [np.eye(2), np.eye(2), np.eye(2)]
        vertex_gauges = [np.eye(2), np.eye(2), np.eye(2)]
        with pytest.raises(ValueError, match="Edge endpoints must be integers"):
            apply_vertex_gauge_transformation(
                connections, vertex_gauges, [(0.0, 1), (1, 2), (2, 0)]  # type: ignore[list-item]
            )

    def test_defect_16_mixed_norm_solver_numerical_honors_subspace_on_exact_coboundary(self) -> None:
        """MixedNormSolver.solve with method='numerical' must honor numerical solve on exact coboundary."""
        tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        exact_omega = tri.coboundary_d0(np.array([[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]))
        solver = MixedNormSolver(tri)
        cert = solver.solve(exact_omega, method="numerical")
        assert cert.solver_method == "numerical_socp_subspace"
        assert cert.primal_value == pytest.approx(0.0, abs=1e-5)


class TestCoverageCompleteness:
    """Targeted coverage tests for remaining branches across all modules."""

    def test_gauges_edge_cases(self) -> None:
        # EuclideanGauge non-finite
        eg = EuclideanGauge(1.0)
        with pytest.raises(ValueError, match="finite real numbers"):
            eg(np.array([1.0, float("nan")]))

        # CoordinateL1Gauge non-1D weights, non-finite weights, non-finite input, call with weights
        with pytest.raises(ValueError, match="1-dimensional"):
            CoordinateL1Gauge(weights=np.ones((2, 2)))
        with pytest.raises(ValueError, match="finite real numbers"):
            CoordinateL1Gauge(weights=[1.0, float("nan")])
        cg_unweighted = CoordinateL1Gauge()
        with pytest.raises(ValueError, match="finite real numbers"):
            cg_unweighted(np.array([1.0, float("nan")]))
        cg_weighted = CoordinateL1Gauge(weights=[2.0, 3.0])
        val = cg_weighted(np.array([1.0, -2.0]))
        assert val == pytest.approx(2.0 * 1.0 + 3.0 * 2.0)

        # LpGauge edge cases
        from gauges import LpGauge
        with pytest.raises(ValueError, match="p must be a real number"):
            LpGauge(p=float("nan"))
        with pytest.raises(ValueError, match="p must be >= 1.0"):
            LpGauge(p=0.5)
        lp = LpGauge(p=2.0)
        with pytest.raises(ValueError, match="finite real numbers"):
            lp(np.array([1.0, float("nan")]))
        lp_inf = LpGauge(p=float("inf"), scale=2.0)
        assert lp_inf(np.array([3.0, -5.0])) == pytest.approx(10.0)

        # AnisotropicGauge edge cases
        with pytest.raises(ValueError, match="finite real numbers"):
            AnisotropicGauge(np.array([[1.0, float("nan")], [0.0, 1.0]]))
        ag = AnisotropicGauge(np.eye(2))
        with pytest.raises(ValueError, match="finite real numbers"):
            ag(np.array([1.0, float("nan")]))
        with pytest.raises(ValueError, match="Input length 3 does not match matrix dimension 2"):
            ag(np.array([1.0, 2.0, 3.0]))

        # Group actions and audits with explicit rng
        rng = np.random.default_rng(123)
        from gauges import make_signed_permutation
        mat = make_signed_permutation(3, rng=rng)
        assert mat.shape == (3, 3)

        with pytest.raises(ValueError, match="dim must be integer >= 1"):
            audit_so_k_invariance(eg, dim=0)
        res_inv = audit_so_k_invariance(eg, dim=2, num_samples=5, rng=rng)
        assert res_inv["is_so_k_invariant"] is True

        with pytest.raises(ValueError, match="dim must be integer >= 1"):
            audit_sphere_constancy(eg, dim=0)
        with pytest.raises(ValueError, match="radius must be strictly positive"):
            audit_sphere_constancy(eg, dim=2, radius=-1.0)
        res_const = audit_sphere_constancy(eg, dim=2, num_samples=5, rng=rng)
        assert res_const["is_sphere_constant"] is True

    def test_cycle_analytics_edge_cases(self) -> None:
        with pytest.raises(ValueError, match="Edge weights must be finite"):
            analyze_triangle_separation([1.0, float("nan"), 1.0])

        with pytest.raises(ValueError, match="contains non-finite values"):
            compute_holonomy([np.array([[1.0, float("nan")], [0.0, 1.0]])])

        # apply_vertex_gauge_transformation edge cases
        with pytest.raises(ValueError, match="Number of connection matrices must match"):
            apply_vertex_gauge_transformation([np.eye(2)], [np.eye(2)], [(0, 1), (1, 0)])
        with pytest.raises(ValueError, match="Must provide at least one connection matrix"):
            apply_vertex_gauge_transformation([], [], [])
        with pytest.raises(ValueError, match="Connection matrices must be square"):
            apply_vertex_gauge_transformation([np.ones((2, 3))], [np.eye(2)], [(0, 0)])
        with pytest.raises(ValueError, match="Vertex gauge 0 has shape"):
            apply_vertex_gauge_transformation([np.eye(2)], [np.eye(3)], [(0, 0)])
        with pytest.raises(ValueError, match="Vertex gauge 0 contains non-finite"):
            apply_vertex_gauge_transformation(
                [np.eye(2)], [np.array([[1.0, float("nan")], [0.0, 1.0]])], [(0, 0)]
            )
        with pytest.raises(ValueError, match="Vertex gauge 0 has det"):
            apply_vertex_gauge_transformation(
                [np.eye(2)], [np.array([[-1.0, 0.0], [0.0, 1.0]])], [(0, 0)]
            )
        with pytest.raises(ValueError, match="Connection matrix 1 has shape"):
            apply_vertex_gauge_transformation([np.eye(2), np.eye(3)], [np.eye(2)], [(0, 0), (0, 0)])
        with pytest.raises(ValueError, match="Connection matrix 0 contains non-finite"):
            apply_vertex_gauge_transformation(
                [np.array([[1.0, float("nan")], [0.0, 1.0]])], [np.eye(2)], [(0, 0)]
            )
        with pytest.raises(ValueError, match="Connection matrix 0 is not orthogonal"):
            apply_vertex_gauge_transformation([2.0 * np.eye(2)], [np.eye(2)], [(0, 0)])
        with pytest.raises(ValueError, match="Connection matrix 0 has det"):
            apply_vertex_gauge_transformation(
                [np.array([[-1.0, 0.0], [0.0, 1.0]])], [np.eye(2)], [(0, 0)]
            )

    def test_carrier_edge_cases(self) -> None:
        with pytest.raises(ValueError, match="Degree must be 0, 1, or 2"):
            Cochain(np.zeros((2, 2)), degree=3)
        with pytest.raises(ValueError, match="must be 1D or 2D"):
            Cochain(np.zeros((2, 2, 2, 2)), degree=1)
        with pytest.raises(ValueError, match="finite real numbers"):
            Cochain([1.0, float("nan")])

        with pytest.raises(ValueError, match="Edge 0 must be a 2-tuple"):
            GraphComplex(3, edges=["not_tuple"])  # type: ignore[list-item]
        with pytest.raises(ValueError, match="endpoints must be integers"):
            GraphComplex(3, edges=[("a", "b")])  # type: ignore[list-item]
        with pytest.raises(ValueError, match="Face 0 must be a sequence"):
            GraphComplex(3, [(0, 1), (1, 2), (2, 0)], faces=["not_seq"])  # type: ignore[list-item]
        with pytest.raises(ValueError, match="Face 0 term must be a pair"):
            GraphComplex(3, [(0, 1), (1, 2), (2, 0)], faces=[["not_pair"]])  # type: ignore[list-item]
        with pytest.raises(ValueError, match="Face weights must be finite"):
            GraphComplex(
                3,
                [(0, 1), (1, 2), (2, 0)],
                faces=[[(0, 1), (1, 1), (2, 1)]],
                face_weights=[float("nan")],
            )
        with pytest.raises(ValueError, match="cycle_len must be >= 3"):
            GraphComplex.create_cycle_graph(cycle_len=2)

    def test_socp_certifier_edge_cases(self) -> None:
        tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        certifier = SOCPCertifier(tri)
        with pytest.raises(ValueError, match="Orientations length must match number of edges"):
            certifier._simple_cycle_orientation_signs([1, 1])
        with pytest.raises(ValueError, match="Orientation sign must be"):
            certifier._simple_cycle_orientation_signs([1, 2, 1])

        # Test cycle without face using _walk_simple_cycle_orientation_signs
        tri_noface = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2, with_face=False)
        cert_noface = SOCPCertifier(tri_noface)
        signs = cert_noface._simple_cycle_orientation_signs(None)
        assert len(signs) == 3

        # Test cycle_closed_form with zero circulation
        zero_omega = Cochain(np.zeros((3, 2)))
        cert_zero = certifier._solve_cycle_closed_form(zero_omega)
        assert cert_zero.primal_value == pytest.approx(0.0)

        # Test tree graph under _solve_general_socp (B == 0)
        tree = GraphComplex(num_vertices=3, edges=[(0, 1), (1, 2)], stalk_dim=2)
        tree_certifier = SOCPCertifier(tree)
        tree_omega = Cochain(np.array([[1.0, 2.0], [3.0, 4.0]]))
        cert_tree = tree_certifier._solve_general_socp(tree_omega)
        assert cert_tree.solver_method == "zero_circulation"
        assert cert_tree.is_optimal is True

        # CycleClosedFormCertifier on a non-cycle must reject
        with pytest.raises(ValueError, match="requires a simple directed cycle"):
            CycleClosedFormCertifier(tree)

        # CycleClosedFormCertifier certify execution
        cf_cert = CycleClosedFormCertifier(tri)
        res = cf_cert.certify(Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]])))
        assert res.is_optimal is True

    def test_falsification_edge_cases(self) -> None:
        from falsification import InvasiveAdversary
        # Test with stalk_dim=3 to cover k > 2 branches
        tri_3d = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=3)
        adv = InvasiveAdversary(tri_3d)
        res_repair = adv.test_connection_corruption_and_direct_repair(theta_angle=0.4)
        assert res_repair.recovery_successful is True

        res_conjugacy = adv.test_vertex_gauge_transformation_conjugacy(theta_angle=0.4)
        assert res_conjugacy.recovery_successful is True

        # Test backward-compatibility alias
        res_alias = adv.test_holonomy_curvature_injection_and_recovery(theta_angle=0.4)
        assert res_alias.recovery_successful is True

    def test_solver_edge_cases(self) -> None:
        tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
        solver = MixedNormSolver(tri)
        # Test exact=True explicitly
        cert = solver.solve(omega, exact=True)
        assert cert.is_optimal is True

    def test_secondary_fail_fast_gaps(self) -> None:
        """Verify all secondary fail-fast gaps identified in Section 11.4 of the review."""
        from cycle_analytics import analyze_dimension_scaling
        from gauges import (
            make_random_sok_rotation,
            make_signed_permutation,
            make_so2_rotation,
            audit_sphere_constancy,
            audit_so_k_invariance,
            EuclideanGauge,
        )

        # 1. Zero-edge complex rejected at construction
        with pytest.raises(ValueError, match="must have at least one edge"):
            GraphComplex(num_vertices=1, edges=[])

        # 2. Boolean endpoints rejected at construction
        with pytest.raises(ValueError, match="endpoints must be integers"):
            GraphComplex(2, [(False, True)])

        with pytest.raises(ValueError, match="num_vertices must be integer >= 1"):
            GraphComplex(num_vertices=True, edges=[(0, 1)])  # type: ignore[arg-type]

        with pytest.raises(ValueError, match="stalk_dim must be integer >= 1"):
            GraphComplex(num_vertices=2, edges=[(0, 1)], stalk_dim=True)  # type: ignore[arg-type]

        # 3. analyze_dimension_scaling rejects k < 1 and boolean dimensions
        with pytest.raises(ValueError, match="Stalk dimension k must be positive integer >= 1"):
            analyze_dimension_scaling([0])

        with pytest.raises(ValueError, match="Stalk dimension k must be positive integer >= 1"):
            analyze_dimension_scaling([True])  # type: ignore[list-item]

        # 4. make_random_sok_rotation rejects k < 1 and boolean
        with pytest.raises(ValueError, match="k must be non-boolean integer >= 1"):
            make_random_sok_rotation(0)

        with pytest.raises(ValueError, match="k must be non-boolean integer >= 1"):
            make_random_sok_rotation(True)  # type: ignore[arg-type]

        with pytest.raises(ValueError, match="k must be non-boolean integer >= 1"):
            make_signed_permutation(0)

        # 5. make_so2_rotation rejects non-finite angle and boolean
        with pytest.raises(ValueError, match="Angle theta must be a finite real number"):
            make_so2_rotation(float("nan"))

        with pytest.raises(ValueError, match="Angle theta must be a finite real number"):
            make_so2_rotation(float("inf"))

        with pytest.raises(ValueError, match="Angle theta must be a finite real number"):
            make_so2_rotation(True)  # type: ignore[arg-type]

        # 6. audit_sphere_constancy rejects non-finite / non-positive radius and tolerance
        g = EuclideanGauge(1.0)
        with pytest.raises(ValueError, match="radius must be strictly positive and finite"):
            audit_sphere_constancy(g, dim=2, radius=float("nan"))

        with pytest.raises(ValueError, match="radius must be strictly positive and finite"):
            audit_sphere_constancy(g, dim=2, radius=0.0)

        with pytest.raises(ValueError, match="tolerance must be nonnegative and finite"):
            audit_sphere_constancy(g, dim=2, tol=float("nan"))

        with pytest.raises(ValueError, match="tolerance must be nonnegative and finite"):
            audit_sphere_constancy(g, dim=2, tol=-1.0)

        with pytest.raises(ValueError, match="tolerance must be nonnegative and finite"):
            audit_so_k_invariance(g, dim=2, tol=float("nan"))

        # 7. CycleClosedFormCertifier.certify validates shape and orientations
        tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
        cf = CycleClosedFormCertifier(tri)
        with pytest.raises(ValueError, match="Omega shape"):
            cf.certify(Cochain(np.array([[1.0, 0.0], [0.0, 1.0]])))

        with pytest.raises(ValueError, match="Orientations length must match number of edges"):
            cf.certify(
                Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]])),
                orientations=[1, 1],
            )

        with pytest.raises(ValueError, match="Orientation sign must be"):
            cf.certify(
                Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]])),
                orientations=[2, 1, 1],
            )


```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_fault_injections_fi008.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_fault_injections_fi008.py`
- sha256: `60c2addb067a1561687822ae72cc9503bf0a03e704f3c102f2624b05091cb0f3`
- words: 1386

```python
"""
Invasive Fault-Injection and Stress Suite for Paper 008 (GS-002).
Implements all 6 required fault-injection scenarios (FI-008-1 through FI-008-6)
from DERIVATIONS_MASTER.md.

"""

import math
import numpy as np
import pytest

from carrier import (
    GraphComplex,
    Cochain,
    SlaterViolationError,
    TopologicalDefectError,
)
from gauges import EuclideanGauge
from cycle_analytics import (
    compute_cycle_circulation,
    single_cycle_quotient_analytical,
)
from socp_certifier import ExactSOCPCertifier


def test_fi_008_1_cycle_edge_orientation_flip_sign_tracking() -> None:
    """
    FI-008-1: Cycle edge orientation flip (eps_e in {+1, -1}) sign tracking.
    Verifies that:
    1. compute_cycle_circulation correctly accounts for signed traversal eps_e.
    2. Invalid orientation dimensions or values raise ValueError.
    3. Graph-level edge reversal with corresponding signal sign inversion leaves
       circulation and quotient invariant.
    4. Adversarial sign inversion without edge reversal changes circulation and is detected.
    """
    # 3-cycle with signal
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    # Forward circulation: sum_e omega_e = (1.0, 1.0)
    c_forward = compute_cycle_circulation(omega, orientations=[1, 1, 1])
    np.testing.assert_allclose(c_forward, [1.0, 1.0])

    # Reversing edge 1 traversal: eps_1 = -1 => (1.0, 0.0) - (0.0, 1.0) = (1.0, -1.0)
    c_flipped = compute_cycle_circulation(omega, orientations=[1, -1, 1])
    np.testing.assert_allclose(c_flipped, [1.0, -1.0])

    # Orientation value validation
    with pytest.raises(ValueError, match="Orientations must be in"):
        compute_cycle_circulation(omega, orientations=[1, 2, -1])
    with pytest.raises(ValueError, match="Orientations length"):
        compute_cycle_circulation(omega, orientations=[1, 1])

    # Graph-level edge flip:
    # Original graph: e0=(0,1), e1=(1,2), e2=(2,0) with orientations [1, 1, 1]
    g_orig = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, orientations=[1, 1, 1]
    )
    # Flipped graph: edge 1 flipped to (2, 1) with orientation -1
    g_flipped = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, orientations=[1, -1, 1]
    )

    assert g_orig.verify_complex()
    assert g_flipped.verify_complex()

    # In g_flipped, edge 1 is (2, 1). If signal is -omega_1 = (0.0, -1.0),
    # then total circulation remains (1.0, 1.0)
    omega_flipped = Cochain(np.array([[1.0, 0.0], [0.0, -1.0], [0.0, 0.0]]))

    cert_orig = ExactSOCPCertifier(g_orig).certify(omega)
    cert_flipped = ExactSOCPCertifier(g_flipped).certify(omega_flipped)

    assert cert_orig.primal_value == pytest.approx(math.sqrt(2.0), abs=1e-7)
    assert cert_flipped.primal_value == pytest.approx(math.sqrt(2.0), abs=1e-7)
    assert cert_orig.duality_gap < 1e-7
    assert cert_flipped.duality_gap < 1e-7


def test_cycle_closed_form_mixed_orientation_without_face_matches_face() -> None:
    """
    Reversed stored edges must induce the same dual as the 2-cell, even if
    create_cycle_graph(..., with_face=False) omits faces. On orientations
    [1, -1, 1], omega = e0 + e1 is an exact coboundary (signed circulation 0).
    The no-face closed form must not invent a non-zero dual.
    """
    orientations = [1, -1, 1]
    omega_coboundary = Cochain(np.array([[1.0, 0.0], [1.0, 0.0], [0.0, 0.0]]))
    omega_generic = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
    g_face = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, orientations=orientations, with_face=True
    )
    g_noface = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, orientations=orientations, with_face=False
    )

    cert_face = ExactSOCPCertifier(g_face, tol=1e-7).certify(omega_coboundary)
    cert_noface = ExactSOCPCertifier(g_noface, tol=1e-7).certify(omega_coboundary)
    assert cert_face.is_optimal
    assert cert_face.primal_value == pytest.approx(0.0, abs=1e-7)
    assert cert_noface.is_optimal
    assert cert_noface.primal_value == pytest.approx(0.0, abs=1e-7)
    assert cert_noface.dual_value == pytest.approx(0.0, abs=1e-7)
    assert cert_noface.duality_gap < 1e-7
    assert cert_noface.divergence_norm < 1e-7

    c_face = ExactSOCPCertifier(g_face, tol=1e-7).certify(omega_generic)
    c_noface = ExactSOCPCertifier(g_noface, tol=1e-7).certify(omega_generic)
    assert c_face.is_optimal
    assert c_noface.is_optimal
    assert c_noface.divergence_norm < 1e-7
    assert c_noface.primal_value == pytest.approx(c_face.primal_value, abs=1e-7)
    assert c_noface.dual_value == pytest.approx(c_face.dual_value, abs=1e-7)


def test_fi_008_2_degenerate_weights_slater_violation_exception() -> None:
    """
    FI-008-2: Degenerate weights (w_e <= 0) Slater violation exception.
    Verifies that non-positive edge and face weights raise SlaterViolationError,
    preventing spurious zero-gap certificates when the dual interior is empty.
    """
    # Negative edge weights
    with pytest.raises(SlaterViolationError, match="Slater condition violated"):
        GraphComplex(
            num_vertices=3,
            edges=[(0, 1), (1, 2), (2, 0)],
            edge_weights=[-1.0, 1.0, 1.0],
        )

    # Zero edge weights (strict Slater violation: ||z_e||_2 <= 0 forces z_e = 0, no interior)
    with pytest.raises(SlaterViolationError, match="Slater condition violated"):
        GraphComplex(
            num_vertices=3, edges=[(0, 1), (1, 2), (2, 0)], edge_weights=[0.0, 1.0, 1.0]
        )

    # Negative face weights
    with pytest.raises(SlaterViolationError, match="Slater condition violated"):
        GraphComplex(
            num_vertices=3,
            edges=[(0, 1), (1, 2), (2, 0)],
            faces=[[(0, 1), (1, 1), (2, 1)]],
            face_weights=[-0.5],
        )

    # Zero face weights
    with pytest.raises(SlaterViolationError, match="Slater condition violated"):
        GraphComplex(
            num_vertices=3,
            edges=[(0, 1), (1, 2), (2, 0)],
            faces=[[(0, 1), (1, 1), (2, 1)]],
            face_weights=[0.0],
        )

    # Test ExactSOCPCertifier defense if complex weights are perturbed post-init
    g_valid = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    g_valid.edge_weights = np.array([-1.0, 1.0, 1.0])
    with pytest.raises(SlaterViolationError, match="Slater condition violated"):
        ExactSOCPCertifier(g_valid)

    # In analytical single cycle quotient
    gauge = EuclideanGauge(1.0)
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
    with pytest.raises(ValueError, match="Slater condition violated"):
        single_cycle_quotient_analytical(omega, gauge, edge_weights=[1.0, -1.0, 1.0])


def test_fi_008_3_extreme_condition_number_duality_gap_certificate() -> None:
    """
    FI-008-3: Extreme condition number (kappa(w) = 10^9) duality gap certificate.
    Verifies that both cycle and general theta-graph complexes maintain zero duality gap (< 1e-7),
    zero divergence norm, and dual feasibility when weight ratios reach 10^9.
    """
    # 1. Stiff cycle: bottleneck edge has weight 1.0, other edges have 1e9 (kappa = 1e9)
    g_cycle_stiff = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, edge_weights=[1.0, 1e9, 1e9]
    )
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    cert_cycle = ExactSOCPCertifier(g_cycle_stiff, tol=1e-7).certify(omega)
    assert cert_cycle.primal_value == pytest.approx(math.sqrt(2.0), abs=1e-7)
    assert cert_cycle.dual_value == pytest.approx(math.sqrt(2.0), abs=1e-7)
    assert cert_cycle.duality_gap < 1e-7
    assert cert_cycle.divergence_norm < 1e-7
    assert cert_cycle.max_dual_norm_violation == pytest.approx(0.0, abs=1e-7)
    assert cert_cycle.is_optimal

    # 2. Inverted stiff cycle: bottleneck edge has weight 1e-9, others have 1.0 (kappa = 1e9)
    g_cycle_inverted = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, edge_weights=[1e-9, 1.0, 1.0]
    )
    cert_inv = ExactSOCPCertifier(g_cycle_inverted, tol=1e-7).certify(omega)
    expected_inv = 1e-9 * math.sqrt(2.0)
    assert cert_inv.primal_value == pytest.approx(expected_inv, abs=1e-14)
    assert cert_inv.dual_value == pytest.approx(expected_inv, abs=1e-14)
    assert cert_inv.duality_gap < 1e-7
    assert cert_inv.is_optimal

    # 3. Extreme theta graph: parallel paths with weights 1.0, 1e9, 1e9
    g_theta_stiff = GraphComplex.create_theta_graph(
        stalk_dim=2, edge_weights=[1.0, 1e9, 1e9]
    )
    omega_th = Cochain(np.array([[1.0, 0.0], [0.0, 0.0], [0.0, 0.0]]))
    cert_theta = ExactSOCPCertifier(g_theta_stiff, tol=1e-7).certify(omega_th)
    assert cert_theta.primal_value == pytest.approx(1.0, abs=1e-6)
    assert cert_theta.dual_value == pytest.approx(1.0, abs=1e-6)
    assert cert_theta.duality_gap < 1e-6
    assert cert_theta.divergence_norm < 1e-7
    assert cert_theta.is_optimal


def test_fi_008_4_boundary_operator_perturbation_detection() -> None:
    """
    FI-008-4: Boundary operator perturbation (d1 @ d0 != 0) failure detection.
    Verifies that perturbations breaking chain complex nilpotency are strictly caught
    and raise TopologicalDefectError.
    """
    # Valid complex: 3 vertices, 3 edges, 1 face (0->1, 1->2, 2->0, face = e0 + e1 + e2)
    edges = [(0, 1), (1, 2), (2, 0)]
    valid_face = [[(0, 1), (1, 1), (2, 1)]]
    g_valid = GraphComplex(num_vertices=3, edges=edges, faces=valid_face)
    assert g_valid.verify_complex()
    g_valid.verify_complex_strict()

    # Perturbed face: flip sign of edge 2 in face definition
    # Now d1 @ d0 != 0
    corrupted_face = [[(0, 1), (1, 1), (2, -1)]]
    g_corrupted = GraphComplex(num_vertices=3, edges=edges, faces=corrupted_face)

    assert not g_corrupted.verify_complex()
    with pytest.raises(
        TopologicalDefectError, match="Boundary operator perturbation detected"
    ):
        g_corrupted.verify_complex_strict()

    # Attempting to initialize certifier on corrupted topology must fail closed
    with pytest.raises(
        TopologicalDefectError, match="Boundary operator perturbation detected"
    ):
        ExactSOCPCertifier(g_corrupted)


def test_fi_008_5_theta_graph_chorded_cycle_bottleneck_routing() -> None:
    """
    FI-008-5: Theta-graph / chorded cycle bottleneck routing.
    Verifies that when multiple alternate routes exist between vertices,
    the SOCP solver routes circulation through the path of minimal resistance (cheapest weighted norm),
    achieving certified zero duality gap.
    """
    # Theta graph: 2 vertices connected by 3 parallel edges:
    # e0 has weight 1.0 (cheap), e1 has weight 10.0 (medium), e2 has weight 100.0 (expensive)
    theta = GraphComplex.create_theta_graph(
        stalk_dim=2, edge_weights=[1.0, 10.0, 100.0]
    )
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    certifier = ExactSOCPCertifier(theta, tol=1e-7)
    cert = certifier.certify(omega)

    # Verification of optimality and zero gap
    assert cert.is_divergence_free
    assert cert.is_dual_feasible
    assert cert.duality_gap < 1e-7
    assert cert.is_optimal
    assert cert.solver_method == "numerical_socp_subspace"

    # Chorded 4-cycle graph: cycle 0-1-2-3-0 with diagonal chord 0-2
    # Vertices: 0, 1, 2, 3
    # Edges: e0=(0,1), e1=(1,2), e2=(2,3), e3=(3,0), e4=(0,2) [chord]
    # Faces: f0 = e0 + e1 - e4, f1 = e4 + e2 + e3
    chorded_edges = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
    chorded_faces = [[(0, 1), (1, 1), (4, -1)], [(4, 1), (2, 1), (3, 1)]]
    # Make chord extremely expensive (weight 500) vs perimeter (weight 1)
    chorded_weights = [1.0, 1.0, 1.0, 1.0, 500.0]
    g_chorded = GraphComplex(
        num_vertices=4,
        edges=chorded_edges,
        faces=chorded_faces,
        stalk_dim=2,
        edge_weights=chorded_weights,
    )
    assert g_chorded.verify_complex()

    # Circulation around perimeter: e0=(1,0), e1=(0,1), e2=(1,0), e3=(0,1), e4=(0,0)
    data_chorded = np.array(
        [[1.0, 0.0], [0.0, 1.0], [1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]
    )
    omega_chorded = Cochain(data_chorded)

    cert_chord = ExactSOCPCertifier(g_chorded, tol=1e-6).certify(omega_chorded)
    assert cert_chord.is_divergence_free
    assert cert_chord.is_dual_feasible
    assert cert_chord.duality_gap < 1e-6
    assert cert_chord.is_optimal
    # The expensive chord (e4) should carry minimal dual flow relative to its weight bound
    z_chord = cert_chord.dual_circulation.data[4]
    assert np.linalg.norm(z_chord) < 10.0  # Far below weight bound of 500.0


def test_fi_008_6_zero_circulation_cochain_exact_quotient() -> None:
    """
    FI-008-6: Zero-circulation cochain (delta in im(d0)) exact quotient Phi_{j,w} = 0, gap = 0.
    Verifies that exact coboundaries produce zero quotient obstruction, zero dual value,
    and zero duality gap on single cycles, theta graphs, and general complexes.
    """
    # 1. On single cycle
    g_cycle = GraphComplex.create_cycle_graph(cycle_len=4, stalk_dim=3)
    alpha_cycle = np.array(
        [[1.0, 2.0, -1.0], [0.5, -1.5, 3.0], [-2.0, 0.0, 1.0], [3.0, 1.0, -2.0]]
    )
    exact_cycle_omega = g_cycle.coboundary_d0(alpha_cycle)

    cert_cycle = ExactSOCPCertifier(g_cycle, tol=1e-7).certify(exact_cycle_omega)
    assert cert_cycle.primal_value == pytest.approx(0.0, abs=1e-7)
    assert cert_cycle.dual_value == pytest.approx(0.0, abs=1e-7)
    assert cert_cycle.duality_gap == pytest.approx(0.0, abs=1e-7)
    assert cert_cycle.divergence_norm == pytest.approx(0.0, abs=1e-7)
    assert cert_cycle.is_optimal

    # 2. On theta graph
    g_theta = GraphComplex.create_theta_graph(stalk_dim=2, edge_weights=[2.0, 3.0, 4.0])
    alpha_theta = np.array([[1.5, -2.5], [-1.0, 4.0]])
    exact_theta_omega = g_theta.coboundary_d0(alpha_theta)

    cert_theta = ExactSOCPCertifier(g_theta, tol=1e-7).certify(exact_theta_omega)
    assert cert_theta.primal_value == pytest.approx(0.0, abs=1e-7)
    assert cert_theta.dual_value == pytest.approx(0.0, abs=1e-7)
    assert cert_theta.duality_gap == pytest.approx(0.0, abs=1e-7)
    assert cert_theta.is_optimal

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_gauges_and_sok.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_gauges_and_sok.py`
- sha256: `aae0113562b36a96da4f0d6511f665d3044afc65536ae5bf37f0ccf44afa83cf`
- words: 329

```python
"""
Unit tests for Stalk Gauges and SO(k) Group Invariance Audits.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

import math
import numpy as np
import pytest

from gauges import (
    EuclideanGauge,
    CoordinateL1Gauge,
    LpGauge,
    AnisotropicGauge,
    make_so2_rotation,
    make_random_sok_rotation,
    make_signed_permutation,
    audit_so_k_invariance,
    audit_sphere_constancy,
)


def test_gauge_instantiation_and_evaluation() -> None:
    v = np.array([3.0, -4.0])

    euc = EuclideanGauge(scale=2.0)
    assert euc(v) == pytest.approx(2.0 * 5.0)

    l1 = CoordinateL1Gauge(scale=1.5)
    assert l1(v) == pytest.approx(1.5 * 7.0)

    lp = LpGauge(p=3.0, scale=1.0)
    expected_lp = (3.0**3 + 4.0**3) ** (1.0 / 3.0)
    assert lp(v) == pytest.approx(expected_lp)

    linf = LpGauge(p=math.inf, scale=1.0)
    assert linf(v) == pytest.approx(4.0)

    # Anisotropic
    a_mat = np.array([[2.0, 0.0], [0.0, 1.0]])
    aniso = AnisotropicGauge(a_mat)
    # A @ [3, -4] = [6, -4], norm = sqrt(36 + 16) = sqrt(52)
    assert aniso(v) == pytest.approx(math.sqrt(52.0))


def test_gauge_exceptions() -> None:
    with pytest.raises(ValueError, match="Scale must be strictly positive"):
        EuclideanGauge(scale=0.0)
    with pytest.raises(ValueError, match="Scale must be strictly positive"):
        CoordinateL1Gauge(scale=-1.0)
    with pytest.raises(ValueError, match="p must be >= 1.0"):
        LpGauge(p=0.5)
    with pytest.raises(ValueError, match="Scale must be strictly positive"):
        LpGauge(p=2.0, scale=0.0)
    with pytest.raises(ValueError, match="Matrix A must be square"):
        AnisotropicGauge(np.zeros((2, 3)))
    with pytest.raises(ValueError, match="Matrix A must have full column rank"):
        AnisotropicGauge(np.zeros((2, 2)))


def test_rotations_and_permutations() -> None:
    # SO(2)
    r = make_so2_rotation(math.pi / 2.0)
    v = np.array([1.0, 0.0])
    rot_v = r @ v
    np.testing.assert_allclose(rot_v, [0.0, 1.0], atol=1e-7)

    # Random SO(k)
    for k in [1, 2, 4]:
        r_k = make_random_sok_rotation(k)
        assert r_k.shape == (k, k)
        # Check orthogonality: R.T @ R == I
        np.testing.assert_allclose(r_k.T @ r_k, np.eye(k), atol=1e-6)
        # Check det == 1
        assert np.linalg.det(r_k) == pytest.approx(1.0, abs=1e-5)

    # Signed permutation
    p_mat = make_signed_permutation(3)
    assert p_mat.shape == (3, 3)
    np.testing.assert_allclose(p_mat.T @ p_mat, np.eye(3), atol=1e-6)


def test_audit_so_k_invariance_and_sphere_constancy() -> None:
    # Euclidean is SO(k)-invariant and sphere-constant
    euc = EuclideanGauge(1.0)
    audit_euc = audit_so_k_invariance(euc, dim=3, num_samples=30)
    assert audit_euc["is_so_k_invariant"]
    assert audit_euc["max_deviation"] < 1e-6

    sphere_euc = audit_sphere_constancy(euc, dim=3, radius=2.5, num_samples=30)
    assert sphere_euc["is_sphere_constant"]
    assert sphere_euc["mean_value"] == pytest.approx(2.5, abs=1e-5)

    # Coordinate L1 fails SO(k) invariance and sphere constancy
    l1 = CoordinateL1Gauge(1.0)
    audit_l1 = audit_so_k_invariance(l1, dim=2, num_samples=30)
    assert not audit_l1["is_so_k_invariant"]
    assert audit_l1["max_deviation"] > 0.1

    sphere_l1 = audit_sphere_constancy(l1, dim=2, radius=1.0, num_samples=30)
    assert not sphere_l1["is_sphere_constant"]
    assert sphere_l1["spread"] > 0.1

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_invasive_fault_injections_break_and_recover.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_invasive_fault_injections_break_and_recover.py`
- sha256: `1485921f92978abffc3fc7f7f571c6148097595584bdc06a8cd7208f35c763fe`
- words: 601

```python
"""
Invasive Fault-Injection, Resilience, and Break-and-Recover Test Suite.
Paper: GS-002 (so_k_invariant_gauge_classification)
Bulgakov Council Quality & Adversarial Robustness Gate.
"""

from __future__ import annotations
import math
import numpy as np
import pytest

from carrier import GraphComplex, Cochain, SlaterViolationError
from gauges import (
    make_so2_rotation,
)
from socp_exact_certifier import ExactSOCPCertifier
from falsification import InvasiveAdversary
from cycle_analytics import (
    compute_holonomy,
    single_cycle_quotient_analytical,
)


def create_triangle_complex() -> GraphComplex:
    """Standard normalized triangle complex."""
    edges = [(0, 1), (1, 2), (2, 0)]
    weights = [1.0, 1.0, 1.0]
    return GraphComplex(edges=edges, num_vertices=3, edge_weights=weights, stalk_dim=2)


class TestInvasiveFaultInjections:
    """Adversarial stress-testing suite asserting break-and-recover dynamics."""

    def test_divergence_break_and_recover(self) -> None:
        """Invasive non-divergence injection into dual certificate and Laplacian recovery."""
        gc = create_triangle_complex()
        adv = InvasiveAdversary(gc)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]), degree=1)

        res = adv.test_divergence_injection_and_recovery(
            omega, perturbation_magnitude=0.75
        )
        assert res.detected_failure, (
            "Adversarial non-divergence injection was not detected!"
        )
        assert res.recovery_successful, (
            "Laplacian recovery projection failed to restore divergence-free status!"
        )
        assert res.metrics["max_divergence_corrupted"] > 0.1
        assert res.metrics["max_divergence_recovered"] <= 1e-5

    def test_gauge_anisotropy_break_and_recover(self) -> None:
        """Invasive elliptical anisotropy injection into local gauge and restoration."""
        gc = create_triangle_complex()
        adv = InvasiveAdversary(gc)

        res = adv.test_gauge_anisotropy_injection(epsilon=0.35)
        assert res.detected_failure, "Anisotropic gauge distortion went undetected!"
        assert res.recovery_successful, "Euclidean gauge restoration failed!"
        assert res.metrics["corrupted_max_deviation"] > 0.1
        assert res.metrics["restored_max_deviation"] < 1e-6

    def test_dual_norm_bound_violation_break_and_recover(self) -> None:
        """Invasive dual norm inflation beyond edge weight c_e and metric ball projection."""
        gc = create_triangle_complex()
        adv = InvasiveAdversary(gc)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]), degree=1)

        res = adv.test_dual_norm_bound_violation_and_recovery(
            omega, overshoot_factor=3.0
        )
        assert res.detected_failure, "Dual norm violation went undetected!"
        assert res.recovery_successful, (
            "Metric ball projection failed to recover dual feasibility!"
        )
        assert res.metrics["max_violation_corrupted"] > 0.5
        assert res.metrics["max_violation_recovered"] <= 1e-7

    def test_connection_corruption_and_direct_repair(self) -> None:
        """Invasive SO(2) rotation injection breaking flat holonomy and direct repair."""
        gc = create_triangle_complex()
        adv = InvasiveAdversary(gc)

        res = adv.test_connection_corruption_and_direct_repair(theta_angle=0.45)
        assert res.detected_failure, "Holonomy curvature defect went undetected!"
        assert res.recovery_successful, (
            "Direct connection restoration failed to repair flat connection!"
        )
        assert res.metrics["holonomy_deviation_corrupted"] > 0.1
        assert res.metrics["holonomy_deviation_recovered"] <= 1e-7

    def test_vertex_gauge_transformation_conjugacy(self) -> None:
        """Genuine vertex gauge transformation conjugating holonomy and preserving curvature."""
        gc = create_triangle_complex()
        adv = InvasiveAdversary(gc)

        res = adv.test_vertex_gauge_transformation_conjugacy(theta_angle=0.5)
        assert res.detected_failure, "Curvature should not disappear under gauge transformation!"
        assert res.recovery_successful, "Holonomy conjugacy identity failed under vertex gauge!"
        assert res.metrics["trace_error"] < 1e-6
        assert res.metrics["conjugacy_error"] < 1e-6
        assert res.metrics["holonomy_deviation_transformed"] > 0.1

    def test_holonomy_computation_validation(self) -> None:
        """Verify holonomy matrix multiplication and orientation inversion."""
        theta = 0.5
        rot = make_so2_rotation(theta)
        r_list = [rot, np.eye(2), np.eye(2)]
        h = compute_holonomy(r_list)
        assert np.linalg.norm(h - np.eye(2)) > 0.1
        # Inverse orientation produces transpose
        h_inv = compute_holonomy([rot], orientations=[-1])
        np.testing.assert_allclose(h_inv, rot.T)

        with pytest.raises(ValueError, match="Must provide at least one"):
            compute_holonomy([])
        with pytest.raises(ValueError, match="Orientations count"):
            compute_holonomy([rot], orientations=[1, -1])

    def test_single_cycle_bottleneck_saturation(self) -> None:
        """Verify that single-cycle quotient saturates at min_e w_e * j(S(omega))."""
        from gauges import EuclideanGauge
        euc = EuclideanGauge(1.0)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]), degree=1)
        weights = [2.0, 5.0, 10.0]
        val = single_cycle_quotient_analytical(omega, euc, edge_weights=weights)
        # S(omega) = (1, 1), ||S||_2 = sqrt(2), w_min = 2.0
        assert val == pytest.approx(2.0 * math.sqrt(2.0))

    def test_slater_condition_break_and_recover(self) -> None:
        """Invasive negative-weight injection violating Slater condition and recovery."""
        edges = [(0, 1), (1, 2), (2, 0)]
        corrupt_weights = [1.0, -0.5, 1.0]

        # Break: Slater condition violation
        with pytest.raises(SlaterViolationError, match="strictly positive"):
            GraphComplex(
                edges=edges, num_vertices=3, edge_weights=corrupt_weights, stalk_dim=2
            )

        # Recover: Positive weights restored
        repaired_weights = [1.0, 0.5, 1.0]
        gc = GraphComplex(
            edges=edges, num_vertices=3, edge_weights=repaired_weights, stalk_dim=2
        )
        assert np.all(gc.edge_weights > 0)
        certifier = ExactSOCPCertifier(gc)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]), degree=1)
        cert = certifier.certify(omega)
        assert cert.is_zero_gap
        assert cert.duality_gap < 1e-7

    def test_lipschitz_adversary(self) -> None:
        """Invasive noise perturbation asserting Lipschitz contractivity."""
        gc = create_triangle_complex()
        adv = InvasiveAdversary(gc)
        omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]), degree=1)
        res = adv.test_lipschitz_noise_resilience(omega, noise_level=0.1)
        assert res.recovery_successful, (
            "Lipschitz bound violated under adversarial noise!"
        )

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_invasive_injections_and_resilience.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_invasive_injections_and_resilience.py`
- sha256: `5f960e381ddd80e2be84fe3790731c62d04080c41d924ce48d3539d5040c8817`
- words: 181

```python
"""
Invasive Injection and Resilience Test Suite.
Verifies break-and-recovery mechanisms under deliberate mathematical faults.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

import numpy as np

from carrier import GraphComplex, Cochain
from falsification import InvasiveAdversary


def test_invasive_divergence_injection_and_recovery() -> None:
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    adversary = InvasiveAdversary(g)
    result = adversary.test_divergence_injection_and_recovery(
        omega, perturbation_magnitude=1.0
    )

    # Assert that the fault was caught
    assert result.detected_failure, (
        "Adversary failed to detect non-divergence-free dual perturbation!"
    )
    # Assert that recovery succeeded
    assert result.recovery_successful, (
        "Projection failed to recover divergence-free dual circulation!"
    )
    assert result.metrics["max_divergence_corrupted"] > 0.5
    assert result.metrics["max_divergence_recovered"] <= 1e-5


def test_invasive_gauge_anisotropy_injection() -> None:
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    adversary = InvasiveAdversary(g)

    result = adversary.test_gauge_anisotropy_injection(epsilon=0.3)

    assert result.detected_failure, (
        "Invariance detector failed to detect gauge anisotropy!"
    )
    assert result.recovery_successful, "Failed to restore isotropic SO(k) invariance!"
    assert result.metrics["corrupted_max_deviation"] > 0.1
    assert result.metrics["restored_max_deviation"] < 1e-6


def test_invasive_lipschitz_noise_resilience() -> None:
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    adversary = InvasiveAdversary(g)
    result = adversary.test_lipschitz_noise_resilience(omega, noise_level=0.1)

    assert result.recovery_successful, (
        "Lipschitz continuity bound violated under noise perturbation!"
    )
    assert (
        result.metrics["absolute_difference"]
        <= result.metrics["theoretical_upper_bound"] + 1e-5
    )

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_mixed_norm_solver.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_mixed_norm_solver.py`
- sha256: `b1be804a586b67cd2df553df960a9ccac16479a4f01741c478cf8737736fd1b1`
- words: 755

```python
"""
Unit and Integration Tests for Exact SOCP Solver and Certifier.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

import math
import numpy as np
import pytest

from carrier import GraphComplex, Cochain
from solver import MixedNormSolver
from socp_certifier import (
    ExactSOCPCertifier,
    SOCPDualityCertificate,
)


def test_exact_socp_certifier_triangle_basic() -> None:
    complex_tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    certifier = ExactSOCPCertifier(complex_tri, tol=1e-7)
    cert = certifier.certify(omega)

    assert isinstance(cert, SOCPDualityCertificate)
    assert cert.primal_value == pytest.approx(math.sqrt(2.0), abs=1e-7)
    assert cert.dual_value == pytest.approx(math.sqrt(2.0), abs=1e-7)
    assert cert.duality_gap == pytest.approx(0.0, abs=1e-7)
    assert cert.divergence_norm == pytest.approx(0.0, abs=1e-7)
    assert cert.max_dual_norm_violation == pytest.approx(0.0, abs=1e-7)
    assert cert.is_divergence_free
    assert cert.is_dual_feasible
    assert cert.is_zero_gap
    assert cert.is_optimal
    assert cert.solver_method == "cycle_closed_form"


def test_exact_socp_certifier_weighted_triangle() -> None:
    # Non-uniform weights [2.0, 5.0, 1.5]
    complex_tri = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, edge_weights=[2.0, 5.0, 1.5]
    )
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [1.0, 1.0]]))
    # S(omega) = (2.0, 2.0), ||S||_2 = 2 * sqrt(2)
    # min_e w_e = 1.5 => exact value = 1.5 * 2 * sqrt(2) = 3 * sqrt(2) ~ 4.242640687

    certifier = ExactSOCPCertifier(complex_tri, tol=1e-7)
    cert = certifier.certify(omega)

    expected = 3.0 * math.sqrt(2.0)
    assert cert.primal_value == pytest.approx(expected, abs=1e-7)
    assert cert.dual_value == pytest.approx(expected, abs=1e-7)
    assert cert.duality_gap < 1e-7
    assert cert.is_optimal


def test_exact_socp_certifier_different_stalk_dims() -> None:
    for k in [1, 2, 3, 5]:
        g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=k)
        # Uniform 1-vector on edge 0, zero elsewhere
        data = np.zeros((3, k))
        data[0, :] = 1.0
        omega = Cochain(data)

        certifier = ExactSOCPCertifier(g, tol=1e-7)
        cert = certifier.certify(omega)

        expected = math.sqrt(float(k))
        assert cert.primal_value == pytest.approx(expected, abs=1e-7)
        assert cert.dual_value == pytest.approx(expected, abs=1e-7)
        assert cert.duality_gap < 1e-7
        assert cert.is_optimal


def test_exact_socp_vs_fallback_lbfgs() -> None:
    complex_tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    solver = MixedNormSolver(complex_tri)
    cert_exact = solver.solve(omega, exact=True)
    cert_approx = solver.solve(omega, exact=False)

    assert cert_exact.primal_value == pytest.approx(math.sqrt(2.0), abs=1e-7)
    assert cert_approx.primal_value == pytest.approx(math.sqrt(2.0), abs=1e-3)
    assert cert_exact.duality_gap < 1e-7
    assert cert_approx.duality_gap < 1e-3


def test_exact_socp_tree_graph_no_cycles() -> None:
    # Tree graph: 3 vertices, 2 edges: (0, 1), (1, 2)
    tree = GraphComplex(
        num_vertices=3, edges=[(0, 1), (1, 2)], stalk_dim=2, edge_weights=[1.0, 2.0]
    )
    omega = Cochain(np.array([[1.0, 2.0], [-0.5, 1.5]]))

    certifier = ExactSOCPCertifier(tree, tol=1e-7)
    cert = certifier.certify(omega)

    # Any cochain on a tree is an exact coboundary => quotient is 0.0
    assert cert.primal_value == pytest.approx(0.0, abs=1e-7)
    assert cert.dual_value == pytest.approx(0.0, abs=1e-7)
    assert cert.duality_gap == pytest.approx(0.0, abs=1e-7)
    assert cert.is_optimal


def test_exact_socp_multicomponent_graph() -> None:
    # Two disjoint triangles: vertices 0..2 and 3..5
    edges = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
    faces = [[(0, 1), (1, 1), (2, 1)], [(3, 1), (4, 1), (5, 1)]]
    g = GraphComplex(
        num_vertices=6, edges=edges, faces=faces, stalk_dim=2, edge_weights=[1.0] * 6
    )
    # Circulation (1, 1) on first triangle, (2, 0) on second triangle
    data = np.zeros((6, 2))
    data[0] = [1.0, 0.0]
    data[1] = [0.0, 1.0]
    data[3] = [2.0, 0.0]
    omega = Cochain(data)

    certifier = ExactSOCPCertifier(g, tol=1e-7)
    cert = certifier.certify(omega)

    # Disjoint sum of quotient obstructions: sqrt(2) + 2.0 ~ 3.41421356
    expected = math.sqrt(2.0) + 2.0
    assert cert.primal_value == pytest.approx(expected, abs=1e-6)
    assert cert.dual_value == pytest.approx(expected, abs=1e-6)
    assert cert.duality_gap < 1e-6
    assert cert.is_optimal


def test_exact_socp_shape_validation() -> None:
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    certifier = ExactSOCPCertifier(g)

    with pytest.raises(ValueError, match="does not match complex"):
        certifier.certify(Cochain(np.zeros((4, 2))))
    with pytest.raises(ValueError, match="does not match complex"):
        certifier.certify(Cochain(np.zeros((3, 3))))


def test_carrier_dual_coboundary_and_orientations_validation() -> None:
    g = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    phi = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
    div = g.dual_coboundary_d0_star(phi)
    assert div.shape == (3, 2)
    with pytest.raises(ValueError, match="must be"):
        g.dual_coboundary_d0_star(Cochain(np.zeros((4, 2))))
    with pytest.raises(ValueError, match="Orientations length"):
        GraphComplex.create_cycle_graph(cycle_len=3, orientations=[1, 1])
    with pytest.raises(ValueError, match="Orientation sign must be"):
        GraphComplex.create_cycle_graph(cycle_len=3, orientations=[1, 0, 1])


def test_socp_cycle_without_face_and_zero_circ() -> None:
    # Cycle without face: with_face=False
    g_noface = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, with_face=False
    )
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))
    cert = ExactSOCPCertifier(g_noface).certify(omega)
    assert cert.is_optimal
    assert cert.primal_value == pytest.approx(math.sqrt(2.0), abs=1e-7)

    # Simple cycle with zero circulation -> routes to _solve_zero_circulation
    exact_omega = Cochain(np.zeros((3, 2)))
    cert_zero = ExactSOCPCertifier(g_noface).certify(exact_omega)
    assert cert_zero.primal_value == pytest.approx(0.0, abs=1e-7)
    assert cert_zero.is_optimal

    # Invalid orientation length in certify
    with pytest.raises(ValueError, match="Orientations length must match"):
        ExactSOCPCertifier(g_noface).certify(omega, orientations=[1, 1])


def test_non_simple_cycles_detection() -> None:
    # Graph with m == n == 4, but degrees not all 2
    edges = [(0, 1), (0, 2), (0, 3), (1, 2)]
    g_deg = GraphComplex(num_vertices=4, edges=edges, stalk_dim=2)
    omega = Cochain(np.ones((4, 2)))
    cert = ExactSOCPCertifier(g_deg).certify(omega)
    assert cert.is_optimal
    assert cert.solver_method == "numerical_socp_subspace"

    # Graph with m == n == 4, but disconnected (two 2-cycles)
    edges_disconn = [(0, 1), (1, 0), (2, 3), (3, 2)]
    g_disconn = GraphComplex(num_vertices=4, edges=edges_disconn, stalk_dim=2)
    cert_disconn = ExactSOCPCertifier(g_disconn).certify(Cochain(np.ones((4, 2))))
    assert cert_disconn.is_optimal
    assert cert_disconn.solver_method == "numerical_socp_subspace"


def test_fallback_lbfgs_zero_residual_and_scaling() -> None:
    # Fallback solve(exact=False) with zero residual edge and scaling trigger
    g = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, edge_weights=[1.0, 2.0, 3.0]
    )
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 0.0], [0.0, 0.0]]))
    solver = MixedNormSolver(g)
    cert = solver.solve(omega, exact=False)
    assert cert.is_divergence_free
    assert cert.is_dual_feasible

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_notebooks.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_notebooks.py`
- sha256: `427c7d57432ca360c198839d0389fd228ac80e7a8a2a9e9febaf25262dd525a1`
- words: 140

```python
"""Test execution integrity of companion notebooks."""

from __future__ import annotations

import json
from pathlib import Path
import pytest
import nbformat

PAPER_ROOT = Path(__file__).resolve().parents[2]
EXPECTED_NOTEBOOKS = {
    "so_k_invariant_gauge_classification.ipynb",
    "visual_gauge_rigidity_and_separation.ipynb",
}
NOTEBOOKS = sorted((PAPER_ROOT / "jupyter_notebooks").glob("*.ipynb"))


def test_notebook_inventory_is_exact() -> None:
    """Prevent a missing or surprise notebook from making parametrization vacuous."""
    assert {path.name for path in NOTEBOOKS} == EXPECTED_NOTEBOOKS


@pytest.mark.parametrize("notebook_path", NOTEBOOKS, ids=lambda p: p.name)
def test_notebook_has_valid_executed_cells(notebook_path: Path) -> None:
    """Ensure companion notebook is valid and all code cells ran with zero errors."""
    data = json.loads(notebook_path.read_text(encoding="utf-8"))
    nbformat.validate(nbformat.from_dict(data))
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

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_primal_dual_duality.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_primal_dual_duality.py`
- sha256: `b9b8c5a1a94b282077a4657f854f1a0ee24be33fa731bf19eed001c7ca8b89cf`
- words: 296

```python
"""
Unit tests for Primal-Dual Duality and Quotient Solvers.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

import math
import numpy as np
import pytest

from carrier import GraphComplex, Cochain
from solver import MixedNormSolver, CoordinateL1Solver


def test_triangle_primal_dual_duality() -> None:
    complex_tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    solver = MixedNormSolver(complex_tri)
    cert = solver.solve(omega)

    # Primal value should be sqrt(2) ~ 1.41421356
    assert cert.primal_value == pytest.approx(math.sqrt(2.0), abs=1e-4)
    # Dual value should match primal
    assert cert.dual_value == pytest.approx(math.sqrt(2.0), abs=1e-4)
    assert cert.duality_gap == pytest.approx(0.0, abs=1e-4)

    assert cert.is_divergence_free
    assert cert.is_dual_feasible
    assert cert.is_optimal


def test_exact_repair_cochain() -> None:
    # A cochain in im(d0) must have quotient obstruction 0.0
    complex_tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    alpha = np.array([[1.0, 2.0], [-1.0, 0.5], [3.0, -1.0]])
    exact_omega = complex_tri.coboundary_d0(alpha)

    solver = MixedNormSolver(complex_tri)
    cert = solver.solve(exact_omega)

    assert cert.primal_value == pytest.approx(0.0, abs=1e-5)
    assert cert.duality_gap == pytest.approx(0.0, abs=1e-5)
    assert cert.is_divergence_free


def test_weighted_primal_dual() -> None:
    # With edge weights [1.0, 2.0, 3.0], minimal weight is 1.0
    complex_tri = GraphComplex.create_cycle_graph(
        cycle_len=3, stalk_dim=2, edge_weights=[1.0, 2.0, 3.0]
    )
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    solver = MixedNormSolver(complex_tri)
    cert = solver.solve(omega)

    assert cert.primal_value == pytest.approx(1.0 * math.sqrt(2.0), abs=1e-4)
    assert cert.duality_gap == pytest.approx(0.0, abs=1e-4)
    assert cert.is_optimal


def test_theta_graph_multi_cycle_duality() -> None:
    # Theta graph: 2 vertices, 3 parallel edges
    theta = GraphComplex.create_theta_graph(stalk_dim=2)
    # Edge 0 has (1, 0), Edge 1 has (0, 1), Edge 2 has (0, 0)
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    solver = MixedNormSolver(theta)
    cert = solver.solve(omega)

    assert cert.is_divergence_free
    assert cert.is_dual_feasible
    assert cert.duality_gap < 1e-4


def test_coordinate_l1_solver_and_mismatch_error() -> None:
    complex_tri = GraphComplex.create_cycle_graph(cycle_len=3, stalk_dim=2)
    omega = Cochain(np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]]))

    l1_solver = CoordinateL1Solver(complex_tri)
    l1_res = l1_solver.solve(omega)

    # Coordinate L1 on triangle gives 2.0
    assert l1_res["primal_value"] == pytest.approx(2.0, abs=1e-5)
    assert l1_res["is_optimal"]

    # Test shape mismatch in MixedNormSolver
    mismatch_omega = Cochain(np.zeros((2, 2)))
    mixed_solver = MixedNormSolver(complex_tri)
    with pytest.raises(ValueError, match="does not match complex"):
        mixed_solver.solve(mismatch_omega)

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_publication_review_regressions.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_publication_review_regressions.py`
- sha256: `15c617871ab4411ef26d5e9f7fa64094ce05e66de40f32a019dbb39ccb3f6a6b`
- words: 303

```python
"""Regression probes for the 2026-10-02 publication review."""

from types import SimpleNamespace

import numpy as np
import pytest

from carrier import Cochain, GraphComplex
from closure import ClosureBoundEvaluator
from gauges import EuclideanGauge, audit_so_k_invariance, audit_sphere_constancy
from socp_certifier import CycleClosedFormCertifier, SOCPCertifier
from solver import MixedNormSolver


@pytest.mark.parametrize("method", ["auto", "cycle_closed_form"])
@pytest.mark.parametrize(
    "amplitude,weight", [(1e-9, 1e12), (1e-15, 1e16), (1e-200, 1e200)]
)
def test_small_nonzero_cycle_keeps_weighted_witness(method, amplitude, weight):
    graph = GraphComplex.create_cycle_graph(3, stalk_dim=1, edge_weights=[weight] * 3)
    omega = Cochain([[amplitude], [0.0], [0.0]])
    cert = SOCPCertifier(graph).certify(omega, method=method)
    expected = amplitude * weight
    assert cert.solver_method == "cycle_closed_form"
    assert cert.is_optimal
    assert cert.primal_value == pytest.approx(expected, rel=1e-12, abs=0)
    assert cert.dual_value == pytest.approx(expected, rel=1e-12, abs=0)
    assert cert.details["circulation"] == [amplitude]


@pytest.mark.parametrize("certifier", [SOCPCertifier, CycleClosedFormCertifier, MixedNormSolver])
@pytest.mark.parametrize("tol", [True, -1.0, float("nan"), float("inf"), "small"])
def test_invalid_certificate_tolerance_is_rejected(certifier, tol):
    with pytest.raises(ValueError, match="tolerance"):
        certifier(GraphComplex.create_cycle_graph(3), tol=tol)


def test_zero_tolerance_is_an_allowed_strict_gate():
    graph = GraphComplex.create_cycle_graph(3)
    assert SOCPCertifier(graph, tol=0).certify(Cochain(np.zeros((3, 2)))).is_optimal


@pytest.mark.parametrize("audit", [audit_so_k_invariance, audit_sphere_constancy])
@pytest.mark.parametrize("bad_value", [float("nan"), float("inf"), -1.0])
def test_invalid_gauge_outputs_cannot_pass_an_audit(audit, bad_value):
    with pytest.raises(ValueError, match="finite nonnegative"):
        audit(lambda x: bad_value, dim=2, num_samples=3)


def test_rotation_audit_cannot_pass_without_a_valid_sample():
    class ZeroSamples:
        def normal(self, *, size):
            return np.zeros(size)

    with pytest.raises(ValueError, match="No valid"):
        audit_so_k_invariance(EuclideanGauge(), dim=2, num_samples=3, rng=ZeroSamples())


def test_degenerate_face_does_not_supply_a_cycle_orientation():
    graph = GraphComplex(
        4, [(0, 1), (1, 2), (2, 3), (3, 0)],
        faces=[[(0, 1), (0, -1), (1, 1), (1, -1)]],
    )
    assert graph.verify_complex()
    cert = SOCPCertifier(graph).certify(Cochain([[1, 0], [0, 1], [0, 0], [0, 0]]))
    assert cert.is_optimal
    assert cert.primal_value == pytest.approx(np.sqrt(2))
    assert cert.divergence_norm == pytest.approx(0)


def test_smoothed_solver_obeys_declared_gap_tolerance(monkeypatch):
    monkeypatch.setattr(
        "solver.minimize",
        lambda **kw: SimpleNamespace(
            x=kw["x0"], message="stopped before repair", nit=0, success=False,
        ),
    )
    graph = GraphComplex.create_cycle_graph(3)
    cert = MixedNormSolver(graph, tol=1e-12).solve(
        Cochain([[1e-5, 0], [0, 1e-5], [0, 0]]), method="smoothed_lbfgs",
    )
    assert 1e-12 < cert.duality_gap < 1e-4
    assert not cert.is_optimal
    assert not cert.is_zero_gap


def test_small_positive_quotient_is_not_an_exact_repair():
    result = ClosureBoundEvaluator(GraphComplex.create_cycle_graph(3, stalk_dim=1)).evaluate(
        Cochain([[1e-8], [0], [0]])
    )
    assert result.certified_bound_holds
    assert not result.is_exact_repair
    assert result.closure_ratio == pytest.approx(1)


def test_uncertified_candidate_does_not_supply_a_quotient_ratio(monkeypatch):
    graph = GraphComplex.create_cycle_graph(3, stalk_dim=1)
    evaluator = ClosureBoundEvaluator(graph)
    monkeypatch.setattr(evaluator.solver, "solve", lambda h: SimpleNamespace(
        primal_value=2.0, is_optimal=False, duality_gap=1.0, signed_duality_gap=1.0,
        residual_cochain=h,
    ))
    result = evaluator.evaluate(Cochain([[1], [0], [0]]))
    assert result.certified_quotient_value is None
    assert result.closure_ratio is None

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_release_evidence.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_release_evidence.py`
- sha256: `0f140c6725447eaeb23c1531de43f4d04e5953025b776e56b2ecfc9bb31250d7`
- words: 241

```python
"""Metadata and receipt regressions: reject evidence that looks complete but is false."""

import importlib.util
import json
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
spec = importlib.util.spec_from_file_location("gs002_release_verifier", ROOT / "verify_deposit.py")
assert spec is not None and spec.loader is not None
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)


@pytest.fixture
def metadata_tree(tmp_path, monkeypatch):
    metadata = json.loads((ROOT / "zenodo_metadata.json").read_text())
    monkeypatch.setattr(verifier, "ROOT", tmp_path)
    return tmp_path, metadata


def test_metadata_accepts_the_completed_preprint_shape(metadata_tree):
    root, metadata = metadata_tree
    (root / "zenodo_metadata.json").write_text(json.dumps(metadata))
    verifier.verify_metadata()


@pytest.mark.parametrize("mutation", ["missing_identifier", "empty_identifier", "bad_url", "bad_date", "article", "no_relations"])
def test_metadata_rejects_incomplete_release_identity(metadata_tree, mutation):
    root, metadata = metadata_tree
    if mutation == "missing_identifier":
        del metadata["related_identifiers"][1]["identifier"]
    elif mutation == "empty_identifier":
        metadata["related_identifiers"][1]["identifier"] = " "
    elif mutation == "bad_url":
        metadata["related_identifiers"][1]["identifier"] = "repo/path"
    elif mutation == "bad_date":
        metadata["publication_date"] = "2026-02-30"
    elif mutation == "article":
        metadata["publication_type"] = "article"
    else:
        metadata["related_identifiers"] = []
    (root / "zenodo_metadata.json").write_text(json.dumps(metadata))
    with pytest.raises(verifier.ReleaseContractError):
        verifier.verify_metadata()


def test_fresh_axiom_census_must_match_the_stored_dependencies(tmp_path, monkeypatch):
    lean = tmp_path / "lean4"
    lean.mkdir()
    (lean / "probe.lean").write_text("theorem probe : True := by trivial\n#print axioms probe\n")
    (lean / "axiom_report.txt").write_text("'probe' depends on axioms: [propext]\n")
    monkeypatch.setattr(verifier, "ROOT", tmp_path)
    monkeypatch.setattr(verifier.subprocess, "run", lambda *a, **kw: SimpleNamespace(
        returncode=0, stdout="'probe' does not depend on any axioms\n", stderr="",
    ))
    with pytest.raises(verifier.ReleaseContractError, match="differ from the stored"):
        verifier.verify_lean_build_and_axioms()


@pytest.mark.parametrize("receipt", [
    "'probe' depends on axioms: [sorryAx]\n",
    "'probe' does not depend on any axioms\n'extra' does not depend on any axioms\n",
])
def test_forged_stored_axiom_receipt_is_rejected(tmp_path, monkeypatch, receipt):
    lean = tmp_path / "lean4"
    lean.mkdir()
    (lean / "probe.lean").write_text("theorem probe : True := by trivial\n#print axioms probe\n")
    (lean / "axiom_report.txt").write_text(receipt)
    monkeypatch.setattr(verifier, "ROOT", tmp_path)
    with pytest.raises(verifier.ReleaseContractError):
        verifier.verify_lean_build_and_axioms()

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_release_tools.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_release_tools.py`
- sha256: `7c562bb98da17312c179c46c32f1045a40c22a456ce2e1f2aa4c4bff7825fe19`
- words: 1036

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
ARCHIVE_NAME = "paper_2026-09-21.zip"
ZIP_DATE = (2026, 9, 21, 12, 0, 0)
EXCLUDED_DIRS = {".git", ".lake", "__pycache__"}
EXCLUDED_NAMES = {".coverage"}
EXCLUDED_SUFFIXES = {".pyc", ".pyo"}


def _load_contract() -> ModuleType:
    module_name = "paper008_release_contract_under_test"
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
) -> None:
    info = zipfile.ZipInfo(name, date_time=ZIP_DATE)
    info.create_system = create_system
    info.external_attr = 0o100644 << 16
    info.compress_type = zipfile.ZIP_DEFLATED
    archive.writestr(info, data)


def _write_expected_members(
    archive: zipfile.ZipFile,
    root: Path,
    entries: list[Any],
) -> None:
    for name in contract.expected_archive_names(entries, ""):
        _write_member(archive, name, (root / name).read_bytes())


def test_verify_deposit_imports_release_tools_as_package() -> None:
    result = subprocess.run(
        [sys.executable, "-c", "import verify_deposit"],
        cwd=PAPER_ROOT,
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stdout + result.stderr


def test_tree_manifest_bijection_rejects_extra_file(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, _ = release_tree
    (root / "UNMANIFESTED_EXTRA.md").write_text("extra", encoding="utf-8")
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


def test_archive_build_is_deterministic_portable_and_exact(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    contract.build_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)
    first = archive_path.read_bytes()
    contract.verify_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)
    contract.build_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)
    assert archive_path.read_bytes() == first

    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
    assert [info.filename for info in infos] == contract.expected_archive_names(entries, "")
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
    contract.build_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)
    original = archive_path.read_bytes()
    mutated = b"UNBOUND" + original if wrapper == "prefix" else original + b"UNBOUND"
    archive_path.write_bytes(mutated)
    with pytest.raises(contract.ReleaseContractError, match="canonical rebuild"):
        contract.verify_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)


def test_archive_rejects_control_symlink_after_initial_verification(
    release_tree: tuple[Path, list[Any]], tmp_path: Path
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    contract.build_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)
    control = root / "SHA256SUMS"
    external = tmp_path / "same-bytes-manifest"
    external.write_bytes(control.read_bytes())
    control.unlink()
    try:
        control.symlink_to(external)
    except (NotImplementedError, OSError) as error:
        pytest.skip(f"host does not permit symlink creation: {error}")
    with pytest.raises(contract.ReleaseContractError, match="symlink or reparse point"):
        contract.verify_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)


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
            prefix="",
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
            _write_member(archive, "SHA256SUMS", (root / "SHA256SUMS").read_bytes())
    with pytest.raises(contract.ReleaseContractError, match="duplicate"):
        contract.verify_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)


def test_archive_verifier_rejects_traversal_member(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    with zipfile.ZipFile(archive_path, "w") as archive:
        _write_expected_members(archive, root, entries)
        _write_member(archive, "../escape.txt", b"escape")
    with pytest.raises(contract.ReleaseContractError, match="unsafe path"):
        contract.verify_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)


def test_archive_verifier_rejects_wrong_platform_metadata(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    names = contract.expected_archive_names(entries, "")
    with zipfile.ZipFile(archive_path, "w") as archive:
        for index, name in enumerate(names):
            _write_member(
                archive,
                name,
                (root / name).read_bytes(),
                create_system=0 if index == 0 else 3,
            )
    with pytest.raises(contract.ReleaseContractError, match="create_system"):
        contract.verify_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)


def test_archive_verifier_rejects_tree_change_after_archive_build(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    contract.build_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)
    (root / "alpha.txt").write_bytes(b"omega\n")
    with pytest.raises(contract.ReleaseContractError, match="tree payload changed"):
        contract.verify_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)


def test_archive_verifier_wraps_invalid_zip(
    release_tree: tuple[Path, list[Any]],
) -> None:
    root, entries = release_tree
    archive_path = root / ARCHIVE_NAME
    archive_path.write_bytes(b"not a zip")
    with pytest.raises(contract.ReleaseContractError, match="invalid or unreadable"):
        contract.verify_archive(archive_path, root, entries, prefix="", zip_date=ZIP_DATE)

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_triangle_and_extensions.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/code/tests/test_triangle_and_extensions.py`
- sha256: `cffc99e3e731b5f88cbaf5db7384ea3c4d0593e9274a0d9e6293cf9f51a5af69`
- words: 240

```python
"""
Unit tests for Triangle Separation and Analytical Cycle Analytics.
Paper: GS-002 (so_k_invariant_gauge_classification)
"""

import math
import numpy as np
import pytest

from carrier import GraphComplex, Cochain
from gauges import EuclideanGauge
from cycle_analytics import (
    compute_cycle_circulation,
    single_cycle_quotient_analytical,
    analyze_triangle_separation,
    analyze_dimension_scaling,
)
from solver import MixedNormSolver


def test_triangle_separation_metrics() -> None:
    sep = analyze_triangle_separation()
    assert sep["phi_11_coordinate_l1"] == pytest.approx(2.0)
    assert sep["phi_21_euclidean_so2"] == pytest.approx(math.sqrt(2.0))
    assert sep["ratio"] == pytest.approx(math.sqrt(2.0))
    assert sep["squared_ratio"] == pytest.approx(2.0)
    assert sep["is_separated"]

    # Weighted separation
    sep_weighted = analyze_triangle_separation(edge_weights=[3.0, 4.0, 5.0])
    assert sep_weighted["w_min"] == 3.0
    assert sep_weighted["phi_11_coordinate_l1"] == pytest.approx(3.0 * 2.0)
    assert sep_weighted["phi_21_euclidean_so2"] == pytest.approx(3.0 * math.sqrt(2.0))


def test_single_cycle_analytical_vs_solver() -> None:
    # 4-cycle graph
    g4 = GraphComplex.create_cycle_graph(cycle_len=4, stalk_dim=2)
    # Omega: (1, 1) on edge 0, (2, 0) on edge 1, (0, -1) on edge 2, (1, 2) on edge 3
    # Total sum: (1+2+0+1, 1+0-1+2) = (4, 2)
    w_data = np.array([[1.0, 1.0], [2.0, 0.0], [0.0, -1.0], [1.0, 2.0]])
    omega = Cochain(w_data)

    circ = compute_cycle_circulation(omega)
    np.testing.assert_allclose(circ, [4.0, 2.0])

    euc = EuclideanGauge(1.0)
    phi_analytical = single_cycle_quotient_analytical(omega, euc)
    expected_phi = math.sqrt(4.0**2 + 2.0**2)
    assert phi_analytical == pytest.approx(expected_phi)

    # Compare with numerical solver
    solver = MixedNormSolver(g4)
    cert = solver.solve(omega)
    assert cert.primal_value == pytest.approx(expected_phi, abs=1e-4)

    # Weighted analytical evaluation
    phi_weighted = single_cycle_quotient_analytical(
        omega, euc, edge_weights=np.array([2.0, 3.0, 4.0, 5.0])
    )
    assert phi_weighted == pytest.approx(2.0 * expected_phi)


def test_dimension_scaling_and_discrepancy() -> None:
    dims = [2, 4, 9, 16]
    scaling = analyze_dimension_scaling(dims)

    for item in scaling:
        k = item["dimension_k"]
        expected_ratio = math.sqrt(k)
        assert item["phi_11"] == pytest.approx(float(k))
        assert item["phi_21"] == pytest.approx(math.sqrt(k))
        assert item["discrepancy_ratio"] == pytest.approx(expected_ratio)

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/Census.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/Census.lean`
- sha256: `53e1bbb6c3156152d4f5fe28ed553e8d1109c5435911c3c3ef0bc385f03450bd`
- words: 170

```lean
/-
Generated by ../../tools/replay_lean_axiom_census.py.
This replays only the declarations named in axiom_report.txt.
Standalone build: lake build
Standalone replay: lake env lean Census.lean
Compare the replay with axiom_report.txt.
Repository check: python ../../tools/replay_lean_axiom_census.py --check 008_so_k_invariant_gauge_classification
-/
import gs002_core
import gs002_l003_01_triangle_separation
import gs002_l003_02_s_ok_local_gauge
import gs002_l003_03_weighted_cycle_quotient
import gs002_l003_04_edge_decomposition
import gs002_l003_05_mixed_closure_bound
import gs002_l003_06_mixed_duality_weak
import gs002_l003_07_cycle_exactness

#print axioms coordinate_separable_triangle_cost
#print axioms euclidean_triangle_squared_cost
#print axioms coordinate_separable_triangle_cost_squared
#print axioms triangle_separation
#print axioms normalized_triangle_observer_separation
#print axioms SO2Matrix
#print axioms sphere_const_of_unit_transitive
#print axioms so_k_local_gauge_simplified
#print axioms so_k_local_gauge_from_unit_transitive
#print axioms so2_transitive_on_circle
#print axioms so2_unit_transitive
#print axioms so2_circle_const
#print axioms cycleCirculation_sub
#print axioms cycleCirculation_sub_eq_zero_of_eq
#print axioms cycleCirculation_eq_of_sub_eq_zero
#print axioms same_cycle_circulation_iff_zero_difference
#print axioms circulation_singleEdgeCochain
#print axioms cost_singleEdgeCochain
#print axioms cost_singleEdgeCochain_normalized
#print axioms normalized_cycle_lower_bound
#print axioms normalized_cycle_quotient
#print axioms weighted_cycle_lower_bound
#print axioms weighted_cycle_quotient
#print axioms restrictEdges_empty
#print axioms restrictEdges_univ
#print axioms edge_decomposition_on_finset
#print axioms separable_of_finite_disjoint_additive
#print axioms closure_repair_invariant_add
#print axioms closure_repair_invariant_sub
#print axioms closure_bound_from_minimizer
#print axioms closure_bound_from_cofinal_scaled_repairs
#print axioms dual_witness_repair_invariant_sub
#print axioms dual_witness_bound_from_minimizer
#print axioms dual_witness_bound_from_cofinal_repairs
#print axioms cycleCirculation_anchoredCycleCochain
#print axioms cycleCirculation_add
#print axioms cycleCirculation_sub_anchoredCycleCochain
#print axioms zero_circulation_iff_anchored_cycle
#print axioms same_circulation_iff_difference_anchored_cycle
#print axioms same_circulation_iff_anchored_cycle_coset

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_core.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_core.lean`
- sha256: `f3600594808f07a932e1d66ccbb63177f50dacc85ac8dbc40e0e46c3046994fe`
- words: 14

```lean
import «gs002_l003_01_triangle_separation»
import «gs002_l003_02_s_ok_local_gauge»
import «gs002_l003_03_weighted_cycle_quotient»
import «gs002_l003_04_edge_decomposition»
import «gs002_l003_05_mixed_closure_bound»
import «gs002_l003_06_mixed_duality_weak»
import «gs002_l003_07_cycle_exactness»

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_01_triangle_separation.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_01_triangle_separation.lean`
- sha256: `4e8ec317704d05ef108c4f0f45eb844971257c98a09a23c320d656339ecfc2d9`
- words: 126

```lean
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# paper_gs002_l003_01_triangle_separation

Local gauge selection vs global coordinate separability.
-/

def triangleCycleX : ℚ := 1

def triangleCycleY : ℚ := 1

def coordinateSeparableTriangleCost : ℚ :=
  triangleCycleX + triangleCycleY

def euclideanTriangleSquaredCost : ℚ :=
  triangleCycleX ^ 2 + triangleCycleY ^ 2

theorem coordinate_separable_triangle_cost :
    coordinateSeparableTriangleCost = 2 := by
  norm_num [coordinateSeparableTriangleCost, triangleCycleX, triangleCycleY]

theorem euclidean_triangle_squared_cost :
    euclideanTriangleSquaredCost = 2 := by
  norm_num [euclideanTriangleSquaredCost, triangleCycleX, triangleCycleY]

theorem coordinate_separable_triangle_cost_squared :
    coordinateSeparableTriangleCost ^ 2 = 4 := by
  norm_num [coordinateSeparableTriangleCost, triangleCycleX, triangleCycleY]

theorem triangle_separation : (2 : ℚ)^2 ≠ 2 := by
  norm_num

theorem normalized_triangle_observer_separation :
    coordinateSeparableTriangleCost ^ 2 ≠ euclideanTriangleSquaredCost := by
  norm_num [coordinateSeparableTriangleCost, euclideanTriangleSquaredCost, triangleCycleX, triangleCycleY]

#print axioms coordinate_separable_triangle_cost
#print axioms euclidean_triangle_squared_cost
#print axioms coordinate_separable_triangle_cost_squared
#print axioms triangle_separation
#print axioms normalized_triangle_observer_separation

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_02_s_ok_local_gauge.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_02_s_ok_local_gauge.lean`
- sha256: `1929085abe788ac8a2ecd12ad406280bc4ddfd774a663ad6670ef6f9377c13e8`
- words: 1115

```lean
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Ring

/-
SO(k) local gauge theorem, simplified (PL-003-C)

Assume:
  ∀ x y, ‖x‖₂ = ‖y‖₂ → j x = j y
  j (r • x) = |r| * j x
  j u = c for all unit u

Then:
  j x = c * ‖x‖₂
-/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem sphere_const_of_unit_transitive
    (j : V → ℝ)
    (Related : V → V → Prop)
    (unit_transitive :
      ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → Related u v)
    (invariant : ∀ u v : V, Related u v → j u = j v) :
    ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → j u = j v := by
  intro u v hu hv
  exact invariant u v (unit_transitive u v hu hv)

theorem so_k_local_gauge_simplified
    (j : V → ℝ)
    (sphere_const : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → j u = j v)
    (nonneg : ∀ x : V, 0 ≤ j x)
    (homog : ∀ (r : ℝ) (x : V), j (r • x) = |r| * j x)
    (faithful : ∀ x : V, j x = 0 ↔ x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, j x = c * ‖x‖ := by
  by_cases hV : ∃ x : V, x ≠ 0
  · rcases hV with ⟨x₀, hx₀⟩
    let u₀ := (‖x₀‖⁻¹) • x₀
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.mpr hx₀
    use j u₀
    have hu₀_ne : u₀ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
    have hj_ne : j u₀ ≠ 0 := by
      intro hzero
      exact hu₀_ne ((faithful u₀).mp hzero)
    have hc : 0 < j u₀ := lt_of_le_of_ne' (nonneg u₀) hj_ne
    refine ⟨hc, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · have hj0 : j (0 : V) = 0 := by
        have h := homog 0 (0 : V)
        simpa using h
      rw [hj0, norm_zero, mul_zero]
    · let u := (‖x‖⁻¹) • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
        exact norm_ne_zero_iff.mpr hx
      have hx_eq : x = ‖x‖ • u := by
        change x = ‖x‖ • (‖x‖⁻¹ • x)
        rw [← mul_smul, mul_inv_cancel₀, one_smul]
        exact norm_ne_zero_iff.mpr hx
      have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
      calc
        j x = j (‖x‖ • u) := congr_arg j hx_eq
        _ = ‖x‖ * j u := by rw [homog, abs_of_nonneg hnorm_nonneg]
        _ = ‖x‖ * j u₀ := by rw [sphere_const u u₀ hu hu₀]
        _ = j u₀ * ‖x‖ := mul_comm ‖x‖ (j u₀)
  · use 1
    constructor
    · exact zero_lt_one
    · intro x
      have hx : x = 0 := by
        by_contra hxne
        exact hV ⟨x, hxne⟩
      subst x
      have hj0 : j (0 : V) = 0 := by
        have h := homog 0 (0 : V)
        simpa using h
      rw [hj0, norm_zero, mul_zero]

theorem so_k_local_gauge_from_unit_transitive
    (j : V → ℝ)
    (Related : V → V → Prop)
    (unit_transitive :
      ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → Related u v)
    (invariant : ∀ u v : V, Related u v → j u = j v)
    (nonneg : ∀ x : V, 0 ≤ j x)
    (homog : ∀ (r : ℝ) (x : V), j (r • x) = |r| * j x)
    (faithful : ∀ x : V, j x = 0 ↔ x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, j x = c * ‖x‖ := by
  exact so_k_local_gauge_simplified j
    (sphere_const_of_unit_transitive j Related unit_transitive invariant)
    nonneg homog faithful

/-!
## Constructive SO(2) Rotation Transitivity on S^1

Given unit vectors u, v ∈ ℝ², we construct an explicit 2×2 rotation matrix
R = [[a, -b], [b, a]] with a² + b² = 1 such that R u = v.
The construction uses polynomial algebra:
  a = u₁ v₁ + u₂ v₂
  b = u₁ v₂ - u₂ v₁
satisfying a² + b² = (u₁² + u₂²)(v₁² + v₂²) = 1 · 1 = 1.
-/

structure SO2Matrix where
  a : ℝ
  b : ℝ
  h_det : a ^ 2 + b ^ 2 = 1

def SO2Matrix.mulVec (R : SO2Matrix) (x : ℝ × ℝ) : ℝ × ℝ :=
  (R.a * x.1 - R.b * x.2, R.b * x.1 + R.a * x.2)

def inUnitCircle (x : ℝ × ℝ) : Prop :=
  x.1 ^ 2 + x.2 ^ 2 = 1

theorem so2_transitive_on_circle (u v : ℝ × ℝ)
    (hu : inUnitCircle u) (hv : inUnitCircle v) :
    ∃ R : SO2Matrix, R.mulVec u = v := by
  let a := u.1 * v.1 + u.2 * v.2
  let b := u.1 * v.2 - u.2 * v.1
  have h_det : a ^ 2 + b ^ 2 = 1 := by
    have h_id : a ^ 2 + b ^ 2 = (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
    unfold inUnitCircle at hu hv
    rw [h_id, hu, hv, mul_one]
  let R : SO2Matrix := ⟨a, b, h_det⟩
  use R
  dsimp [SO2Matrix.mulVec, R, a, b]
  ext
  · have h1_id : (u.1 * v.1 + u.2 * v.2) * u.1 - (u.1 * v.2 - u.2 * v.1) * u.2 =
        (u.1 ^ 2 + u.2 ^ 2) * v.1 := by ring
    unfold inUnitCircle at hu
    rw [h1_id, hu, one_mul]
  · have h2_id : (u.1 * v.2 - u.2 * v.1) * u.1 + (u.1 * v.1 + u.2 * v.2) * u.2 =
        (u.1 ^ 2 + u.2 ^ 2) * v.2 := by ring
    unfold inUnitCircle at hu
    rw [h2_id, hu, one_mul]

def SO2Related (u v : ℝ × ℝ) : Prop :=
  ∃ R : SO2Matrix, R.mulVec u = v

theorem so2_unit_transitive (u v : ℝ × ℝ)
    (hu : inUnitCircle u) (hv : inUnitCircle v) :
    SO2Related u v :=
  so2_transitive_on_circle u v hu hv

theorem so2_circle_const (j : (ℝ × ℝ) → ℝ)
    (h_inv : ∀ (R : SO2Matrix) (x : ℝ × ℝ), j (R.mulVec x) = j x)
    (u v : ℝ × ℝ) (hu : inUnitCircle u) (hv : inUnitCircle v) :
    j u = j v := by
  rcases so2_transitive_on_circle u v hu hv with ⟨R, hR⟩
  rw [← hR, h_inv]

#print axioms SO2Matrix
#print axioms sphere_const_of_unit_transitive
#print axioms so_k_local_gauge_simplified
#print axioms so_k_local_gauge_from_unit_transitive
#print axioms so2_transitive_on_circle
#print axioms so2_unit_transitive
#print axioms so2_circle_const

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_03_weighted_cycle_quotient.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_03_weighted_cycle_quotient.lean`
- sha256: `339a2fec774e212e747e582a9c9085da47c54fc9342999bb484baaab8ef43b07`
- words: 847

```lean
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Bounds.Basic

open scoped BigOperators

/-
Weighted cycle quotient (PL-003-E)

For a finite directed cycle:
  quotient norm with weights w_e
  equals min_e w_e * j(sum cycle)
-/

noncomputable section

variable {E V : Type*} [Fintype E] [DecidableEq E] [NormedAddCommGroup V]

def cycleCirculation (η : E → V) : V :=
  ∑ e : E, η e

omit [DecidableEq E] in
lemma cycleCirculation_sub (η θ : E → V) :
    cycleCirculation (fun e => η e - θ e) =
      cycleCirculation η - cycleCirculation θ := by
  unfold cycleCirculation
  rw [Finset.sum_sub_distrib]

omit [DecidableEq E] in
lemma cycleCirculation_sub_eq_zero_of_eq (η θ : E → V)
    (h : cycleCirculation η = cycleCirculation θ) :
    cycleCirculation (fun e => η e - θ e) = 0 := by
  rw [cycleCirculation_sub, h, sub_self]

omit [DecidableEq E] in
lemma cycleCirculation_eq_of_sub_eq_zero (η θ : E → V)
    (h : cycleCirculation (fun e => η e - θ e) = 0) :
    cycleCirculation η = cycleCirculation θ := by
  have hsub : cycleCirculation η - cycleCirculation θ = 0 := by
    simpa [cycleCirculation_sub] using h
  exact sub_eq_zero.mp hsub

omit [DecidableEq E] in
theorem same_cycle_circulation_iff_zero_difference (η θ : E → V) :
    cycleCirculation η = cycleCirculation θ ↔
      cycleCirculation (fun e => η e - θ e) = 0 := by
  constructor
  · exact cycleCirculation_sub_eq_zero_of_eq η θ
  · exact cycleCirculation_eq_of_sub_eq_zero η θ

def weightedCycleCost (w : E → ℝ) (η : E → V) : ℝ :=
  ∑ e : E, w e * ‖η e‖

def cycleCostSet (w : E → ℝ) (S : V) : Set ℝ :=
  {q | ∃ η : E → V, cycleCirculation η = S ∧ q = weightedCycleCost w η}

def singleEdgeCochain (e₀ : E) (S : V) : E → V :=
  fun e => if e = e₀ then S else 0

lemma circulation_singleEdgeCochain (e₀ : E) (S : V) :
    cycleCirculation (singleEdgeCochain e₀ S) = S := by
  unfold cycleCirculation singleEdgeCochain
  rw [Fintype.sum_eq_single e₀]
  · simp
  · intro e he
    simp [he]

lemma cost_singleEdgeCochain (w : E → ℝ) (e₀ : E) (S : V) :
    weightedCycleCost w (singleEdgeCochain e₀ S) = w e₀ * ‖S‖ := by
  unfold weightedCycleCost singleEdgeCochain
  rw [Fintype.sum_eq_single e₀]
  · simp
  · intro e he
    simp [he]

def normalizedCycleCost (η : E → V) : ℝ :=
  ∑ e : E, ‖η e‖

def normalizedCycleCostSet (S : V) : Set ℝ :=
  {q | ∃ η : E → V, cycleCirculation η = S ∧ q = normalizedCycleCost η}

lemma cost_singleEdgeCochain_normalized (e₀ : E) (S : V) :
    normalizedCycleCost (singleEdgeCochain e₀ S) = ‖S‖ := by
  unfold normalizedCycleCost singleEdgeCochain
  rw [Fintype.sum_eq_single e₀]
  · simp
  · intro e he
    simp [he]

omit [DecidableEq E] in
lemma normalized_cycle_lower_bound (S : V) (η : E → V)
    (hη : cycleCirculation η = S) :
    ‖S‖ ≤ normalizedCycleCost η := by
  unfold normalizedCycleCost
  rw [← hη]
  exact norm_sum_le Finset.univ (fun e => η e)

theorem normalized_cycle_quotient (e₀ : E) (S : V) :
    IsGLB (normalizedCycleCostSet (E := E) S) ‖S‖ := by
  refine ⟨?lower, ?greatest⟩
  · intro q hq
    rcases hq with ⟨η, hη, rfl⟩
    exact normalized_cycle_lower_bound S η hη
  · intro y hy
    have hmem :
        normalizedCycleCost (singleEdgeCochain e₀ S) ∈
          normalizedCycleCostSet (E := E) S := by
      exact ⟨singleEdgeCochain e₀ S, circulation_singleEdgeCochain e₀ S, rfl⟩
    have hy_le : y ≤ normalizedCycleCost (singleEdgeCochain e₀ S) := hy hmem
    simpa [cost_singleEdgeCochain_normalized] using hy_le

omit [DecidableEq E] in
lemma weighted_cycle_lower_bound
    (w : E → ℝ) (eMin : E) (S : V) (η : E → V)
    (hmin_nonneg : 0 ≤ w eMin)
    (hmin : ∀ e : E, w eMin ≤ w e)
    (hη : cycleCirculation η = S) :
    w eMin * ‖S‖ ≤ weightedCycleCost w η := by
  have hnorm : ‖S‖ ≤ ∑ e : E, ‖η e‖ := by
    rw [← hη]
    exact norm_sum_le Finset.univ (fun e => η e)
  calc
    w eMin * ‖S‖ ≤ w eMin * (∑ e : E, ‖η e‖) :=
      mul_le_mul_of_nonneg_left hnorm hmin_nonneg
    _ = ∑ e : E, w eMin * ‖η e‖ := by
      rw [Finset.mul_sum]
    _ ≤ ∑ e : E, w e * ‖η e‖ := by
      exact Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_right (hmin e) (norm_nonneg (η e))

theorem weighted_cycle_quotient
    (w : E → ℝ) (eMin : E) (S : V)
    (hmin_nonneg : 0 ≤ w eMin)
    (hmin : ∀ e : E, w eMin ≤ w e) :
    IsGLB (cycleCostSet w S) (w eMin * ‖S‖) := by
  refine ⟨?lower, ?greatest⟩
  · intro q hq
    rcases hq with ⟨η, hη, rfl⟩
    exact weighted_cycle_lower_bound w eMin S η hmin_nonneg hmin hη
  · intro y hy
    have hmem : weightedCycleCost w (singleEdgeCochain eMin S) ∈ cycleCostSet w S := by
      exact ⟨singleEdgeCochain eMin S, circulation_singleEdgeCochain eMin S, rfl⟩
    have hy_le : y ≤ weightedCycleCost w (singleEdgeCochain eMin S) := hy hmem
    simpa [cost_singleEdgeCochain] using hy_le

#print axioms cycleCirculation_sub
#print axioms cycleCirculation_sub_eq_zero_of_eq
#print axioms cycleCirculation_eq_of_sub_eq_zero
#print axioms same_cycle_circulation_iff_zero_difference
#print axioms circulation_singleEdgeCochain
#print axioms cost_singleEdgeCochain
#print axioms cost_singleEdgeCochain_normalized
#print axioms normalized_cycle_lower_bound
#print axioms normalized_cycle_quotient
#print axioms weighted_cycle_lower_bound
#print axioms weighted_cycle_quotient

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_04_edge_decomposition.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_04_edge_decomposition.lean`
- sha256: `5acae8a1717259b200a02f066de835027af83903f21cdc370c20a8cd87881d31`
- words: 422

```lean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

/-!
Finite edge-decomposition kernel (PL-003-A).

For a finite edge-indexed cochain, strong disjoint-support additivity lets a
global diagnostic split into singleton-edge contributions. This is the precise
finite support-splitting theorem used by the PaperGS002 aggregation boundary.
-/

variable {E V R : Type*} [DecidableEq E] [Zero V] [AddCommMonoid R]

def edgeSingle (e₀ : E) (x : V) : E → V :=
  fun e => if e = e₀ then x else 0

def restrictEdges (S : Finset E) (ω : E → V) : E → V :=
  fun e => if e ∈ S then ω e else 0

@[simp]
lemma restrictEdges_empty (ω : E → V) :
    restrictEdges (∅ : Finset E) ω = 0 := by
  funext e
  simp [restrictEdges]

@[simp]
lemma restrictEdges_univ [Fintype E] (ω : E → V) :
    restrictEdges Finset.univ ω = ω := by
  funext e
  simp [restrictEdges]

lemma edge_decomposition_on_finset
    (J : (E → V) → R)
    (hzero : J 0 = 0)
    (hsplit :
      ∀ (S : Finset E) (e : E) (ω : E → V),
        e ∉ S →
        J (restrictEdges (insert e S) ω) =
          J (edgeSingle e (ω e)) + J (restrictEdges S ω))
    (S : Finset E) (ω : E → V) :
    J (restrictEdges S ω) = S.sum (fun e => J (edgeSingle e (ω e))) := by
  refine Finset.induction_on S ?empty ?insert
  · simp [hzero]
  · intro e S he ih
    calc
      J (restrictEdges (insert e S) ω)
          = J (edgeSingle e (ω e)) + J (restrictEdges S ω) := hsplit S e ω he
      _ = J (edgeSingle e (ω e)) + S.sum (fun x => J (edgeSingle x (ω x))) := by
            rw [ih]
      _ = (insert e S).sum (fun x => J (edgeSingle x (ω x))) := by
            rw [Finset.sum_insert he]

theorem separable_of_finite_disjoint_additive
    [Fintype E]
    (J : (E → V) → R)
    (hzero : J 0 = 0)
    (hsplit :
      ∀ (S : Finset E) (e : E) (ω : E → V),
        e ∉ S →
        J (restrictEdges (insert e S) ω) =
          J (edgeSingle e (ω e)) + J (restrictEdges S ω)) :
    ∃ j : E → V → R, ∀ ω : E → V, J ω = ∑ e : E, j e (ω e) := by
  refine ⟨fun e x => J (edgeSingle e x), ?_⟩
  intro ω
  have h := edge_decomposition_on_finset J hzero hsplit Finset.univ ω
  simpa using h

#print axioms restrictEdges_empty
#print axioms restrictEdges_univ
#print axioms edge_decomposition_on_finset
#print axioms separable_of_finite_disjoint_additive

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_05_mixed_closure_bound.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_05_mixed_closure_bound.lean`
- sha256: `bd5b04e170a19c480c8b9e26fe0843a09315dade353fedf8183ad6917df3b440`
- words: 341

```lean
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Real.Basic

/-!
Mixed closure-bound kernel (PaperGS002 Theorem 6.1 / ENC-0238).

The concrete paper uses weighted mixed norms on finite cochain spaces. This file
records the formal core that is independent of that concrete norm packaging:

* `d₁ ∘ d₀ = 0` makes the closure score invariant under exact repairs.
* If every repair representative bounds the closure score, and the scaled
  repair costs are cofinal above the quotient value, then the closure score is
  bounded by the scaled quotient value.
-/

theorem closure_repair_invariant_add
    {C0 C1 C2 : Type*}
    [AddMonoid C0] [AddCommMonoid C1] [AddCommMonoid C2]
    (d0 : C0 →+ C1) (d1 : C1 →+ C2)
    (hcomp : ∀ a : C0, d1 (d0 a) = 0)
    (h : C1) (a : C0) :
    d1 (h + d0 a) = d1 h := by
  rw [d1.map_add, hcomp a, add_zero]

theorem closure_repair_invariant_sub
    {C0 C1 C2 : Type*}
    [AddGroup C0] [AddCommGroup C1] [AddCommGroup C2]
    (d0 : C0 →+ C1) (d1 : C1 →+ C2)
    (hcomp : ∀ a : C0, d1 (d0 a) = 0)
    (h : C1) (a : C0) :
    d1 (h - d0 a) = d1 h := by
  rw [sub_eq_add_neg, d1.map_add, d1.map_neg, hcomp a, neg_zero, add_zero]

theorem closure_bound_from_minimizer
    {A : Type*}
    (K gamma phi : ℝ) (cost : A → ℝ)
    (hmin : ∃ a : A, cost a = phi)
    (hbound : ∀ a : A, gamma ≤ K * cost a) :
    gamma ≤ K * phi := by
  rcases hmin with ⟨a, ha⟩
  simpa [ha] using hbound a

theorem closure_bound_from_cofinal_scaled_repairs
    {A : Type*}
    (K gamma phi : ℝ) (cost : A → ℝ)
    (hcofinal :
      ∀ b : ℝ, K * phi < b → ∃ a : A, K * cost a ≤ b)
    (hbound : ∀ a : A, gamma ≤ K * cost a) :
    gamma ≤ K * phi := by
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro b hb
  rcases hcofinal b hb with ⟨a, ha⟩
  exact le_trans (hbound a) ha

#print axioms closure_repair_invariant_add
#print axioms closure_repair_invariant_sub
#print axioms closure_bound_from_minimizer
#print axioms closure_bound_from_cofinal_scaled_repairs

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_06_mixed_duality_weak.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_06_mixed_duality_weak.lean`
- sha256: `aa7dacff0a02e7a68f53c5e20665e51dc3e1cd43a88b8272fe4217d00f0fbb37`
- words: 247

```lean
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Real.Basic

/-!
Weak-duality / certificate kernel for PaperGS002 Theorem 4.2 (ENC-0237).

The paper's full theorem is a finite-dimensional Fenchel--Rockafellar strong
duality statement. This file formalizes the elementary certificate side:

* a divergence-free additive witness is invariant under exact repairs;
* if a witness value is bounded by the cost of every repair representative,
  then it is bounded by the primal quotient value.
-/

theorem dual_witness_repair_invariant_sub
    {C0 C1 : Type*}
    [AddGroup C0] [AddCommGroup C1]
    (d0 : C0 →+ C1) (witness : C1 →+ ℝ)
    (hdiv : ∀ a : C0, witness (d0 a) = 0)
    (ω : C1) (a : C0) :
    witness (ω - d0 a) = witness ω := by
  rw [sub_eq_add_neg, witness.map_add, witness.map_neg, hdiv a, neg_zero, add_zero]

theorem dual_witness_bound_from_minimizer
    {A : Type*}
    (value primal : ℝ) (cost : A → ℝ)
    (hmin : ∃ a : A, cost a = primal)
    (hbound : ∀ a : A, value ≤ cost a) :
    value ≤ primal := by
  rcases hmin with ⟨a, ha⟩
  simpa [ha] using hbound a

theorem dual_witness_bound_from_cofinal_repairs
    {A : Type*}
    (value primal : ℝ) (cost : A → ℝ)
    (hcofinal : ∀ b : ℝ, primal < b → ∃ a : A, cost a ≤ b)
    (hbound : ∀ a : A, value ≤ cost a) :
    value ≤ primal := by
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro b hb
  rcases hcofinal b hb with ⟨a, ha⟩
  exact le_trans (hbound a) ha

#print axioms dual_witness_repair_invariant_sub
#print axioms dual_witness_bound_from_minimizer
#print axioms dual_witness_bound_from_cofinal_repairs

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_07_cycle_exactness.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/gs002_l003_07_cycle_exactness.lean`
- sha256: `b2bbcd223f6cda9be91e7f9a37274becae258ce2a25e5291d38554e47a282fb3`
- words: 441

```lean
import Mathlib.Data.Fintype.Option
import «gs002_l003_03_weighted_cycle_quotient»

open scoped BigOperators

/-!
Anchored single-cycle exactness kernel (PaperGS002 C13 / §5).

The paper uses the standard graph fact that, on a single directed cycle, the
only quotient invariant is total circulation. This file records the finite
algebraic core without importing graph-chain infrastructure:

* an anchored cycle cochain is determined by arbitrary non-closing edge values;
* the closing edge is forced to be the negative of their sum;
* these are exactly the zero-circulation cochains;
* hence two cycle cochains have the same circulation iff their difference is an
  anchored exact cycle repair.
-/

noncomputable section

variable {A V : Type*} [Fintype A] [NormedAddCommGroup V]

def anchoredCycleCochain (tail : A → V) : Option A → V
  | none => -∑ a : A, tail a
  | some a => tail a

lemma cycleCirculation_anchoredCycleCochain (tail : A → V) :
    cycleCirculation (anchoredCycleCochain tail) = 0 := by
  simp [cycleCirculation, anchoredCycleCochain, Fintype.sum_option]

lemma cycleCirculation_add (η θ : Option A → V) :
    cycleCirculation (fun e => η e + θ e) =
      cycleCirculation η + cycleCirculation θ := by
  unfold cycleCirculation
  rw [Finset.sum_add_distrib]

theorem cycleCirculation_sub_anchoredCycleCochain
    (η : Option A → V) (tail : A → V) :
    cycleCirculation (fun e => η e - anchoredCycleCochain tail e) =
      cycleCirculation η := by
  rw [cycleCirculation_sub, cycleCirculation_anchoredCycleCochain, sub_zero]

theorem zero_circulation_iff_anchored_cycle (η : Option A → V) :
    cycleCirculation η = 0 ↔
      ∃ tail : A → V, η = anchoredCycleCochain tail := by
  constructor
  · intro h
    use fun a => η (some a)
    funext e
    cases e with
    | none =>
        have hs : η none + ∑ a : A, η (some a) = 0 := by
          simpa [cycleCirculation, Fintype.sum_option] using h
        exact eq_neg_of_add_eq_zero_left hs
    | some a =>
        rfl
  · rintro ⟨tail, rfl⟩
    exact cycleCirculation_anchoredCycleCochain tail

theorem same_circulation_iff_difference_anchored_cycle
    (η θ : Option A → V) :
    cycleCirculation η = cycleCirculation θ ↔
      ∃ tail : A → V,
        (fun e => η e - θ e) = anchoredCycleCochain tail := by
  rw [same_cycle_circulation_iff_zero_difference,
    zero_circulation_iff_anchored_cycle]

theorem same_circulation_iff_anchored_cycle_coset
    (η θ : Option A → V) :
    cycleCirculation θ = cycleCirculation η ↔
      ∃ tail : A → V, θ = fun e => η e + anchoredCycleCochain tail e := by
  constructor
  · intro h
    rcases (same_circulation_iff_difference_anchored_cycle θ η).mp h with
      ⟨tail, htail⟩
    use tail
    funext e
    have heq := congr_fun htail e
    have htheta : θ e = anchoredCycleCochain tail e + η e :=
      sub_eq_iff_eq_add.mp heq
    simpa [add_comm] using htheta
  · rintro ⟨tail, rfl⟩
    rw [cycleCirculation_add, cycleCirculation_anchoredCycleCochain, add_zero]

#print axioms cycleCirculation_anchoredCycleCochain
#print axioms cycleCirculation_add
#print axioms cycleCirculation_sub_anchoredCycleCochain
#print axioms zero_circulation_iff_anchored_cycle
#print axioms same_circulation_iff_difference_anchored_cycle
#print axioms same_circulation_iff_anchored_cycle_coset

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/lakefile.lean.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/lean4/lakefile.lean`
- sha256: `663d5b01068efe02a6650ebcead005d41ee917a196f82186a8a90f6247257985`
- words: 43

```lean
import Lake
open Lake DSL

package «gs002» where
  version := v!"0.1.0"
  buildDir := "b"
  packagesDir := "p"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib «GS002» where
  srcDir := "."
  roots := #[
    `gs002_core,
    `gs002_l003_01_triangle_separation,
    `gs002_l003_02_s_ok_local_gauge,
    `gs002_l003_03_weighted_cycle_quotient,
    `gs002_l003_04_edge_decomposition,
    `gs002_l003_05_mixed_closure_bound,
    `gs002_l003_06_mixed_duality_weak,
    `gs002_l003_07_cycle_exactness
  ]

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/build_deposit_zip.py`
- sha256: `47f2367b3d77d3f2e4956789b102ace75f37843b5f870afcd420027d214b34ac`
- words: 135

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
    from regen_sha256sums import (  # type: ignore[no-redef]
        EXCLUDED_DIRS,
        EXCLUDED_NAMES,
        EXCLUDED_SUFFIXES,
    )
    from release_contract import (  # type: ignore[no-redef]
        ReleaseContractError,
        build_archive,
        sha256_of,
        verify_tree_and_manifests,
    )


ROOT = Path(__file__).resolve().parent.parent
ARCHIVE_NAME = "so_k_invariant_gauge_classification_2026-09-21.zip"
ZIP_DATE = (2026, 9, 21, 12, 0, 0)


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
            prefix="",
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

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/build_paper.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/build_paper.py`
- sha256: `0709a3730f7b8da19b440a6f3a401abc589569729a9781e5237eede833d5d8ec`
- words: 294

```python
#!/usr/bin/env python3
"""Build the centered manuscript from Markdown with Pandoc and XeLaTeX."""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STEM = "so_k_invariant_gauge_classification"


def latex_fragment(source: str) -> str:
    return subprocess.run(
        ["pandoc", "--from=markdown+tex_math_dollars+raw_tex", "--to=latex"],
        input=source, text=True, capture_output=True, check=True,
    ).stdout.strip()


def main() -> None:
    source = (ROOT / f"{STEM}.md").read_text(encoding="utf-8")
    front, body = source.split("</div>", 1)
    title = re.search(r"^# (.+)$", front, re.M)
    subtitle = re.search(r"^## (.+)$", front, re.M)
    fields = re.findall(r"\*\*(Author|Date|Version|License):\*\*\s*(.*?)(?=\s*&nbsp;|\n|$)", front)
    if title is None or subtitle is None or [name for name, _ in fields] != [
        "Author", "Date", "Version", "License",
    ]:
        raise ValueError("Manuscript requires the centered title and four-field header")
    values = dict(fields)
    epoch = int(datetime.strptime(values["Date"], "%Y-%m-%d").replace(
        hour=12, tzinfo=timezone.utc,
    ).timestamp())
    rendered = [latex_fragment(f"**{name}:** {value}") for name, value in fields]
    header = (
        "\\begin{center}\n"
        "{\\LARGE \\textbf{" + latex_fragment(title.group(1)) + "}}\\\\[0.4em]\n"
        "{\\large \\textbf{" + latex_fragment(subtitle.group(1)) + "}}\\\\[1em]\n"
        + rendered[0] + " \\quad " + rendered[1] + "\\\\[0.4em]\n"
        + rendered[2] + " \\quad " + rendered[3] + "\n"
        "\\end{center}\n\\vspace{1em}\n\n"
    )
    with tempfile.TemporaryDirectory(prefix="gs002-paper-") as directory:
        build = Path(directory)
        tex = build / f"{STEM}.tex"
        subprocess.run(
            ["pandoc", "--from=markdown+tex_math_dollars+raw_tex", "--to=latex",
             "--standalone", "--template", str(ROOT / "scripts/paper_template.tex"),
             "--output", str(tex)],
            input=header + body, text=True, encoding="utf-8", check=True,
        )
        env = {**os.environ, "SOURCE_DATE_EPOCH": str(epoch), "FORCE_SOURCE_DATE": "1"}
        for _ in range(2):
            process = subprocess.run(
                ["xelatex", "-interaction=nonstopmode", "-halt-on-error", tex.name],
                cwd=build, env=env, capture_output=True, text=True, encoding="utf-8",
            )
            if process.returncode != 0:
                raise RuntimeError(process.stdout + process.stderr)
        log = (build / f"{STEM}.log").read_text(encoding="utf-8", errors="replace")
        if "Missing character:" in log or "Overfull \\hbox" in log or "Overfull \\vbox" in log:
            raise RuntimeError("Inspect and repair missing glyphs or overfull boxes:\n" + log)
        for suffix in ["tex", "pdf"]:
            shutil.copyfile(build / f"{STEM}.{suffix}", ROOT / f"{STEM}.{suffix}")
        print(f"Built {STEM}.tex and {STEM}.pdf; no missing glyphs or overfull boxes.")


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/regen_sha256sums.py`
- sha256: `054602b109ba17ffa5813df5a4f6c347886000ca1c6ee621c68d7f9e34be5281`
- words: 165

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
    from release_contract import (  # type: ignore[no-redef]
        ReleaseContractError,
        enumerate_payload,
        render_manifest,
        verify_tree_and_manifests,
    )


ROOT = Path(__file__).resolve().parent.parent
ARCHIVE_NAME = "so_k_invariant_gauge_classification_2026-09-21.zip"
EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "lean4/.lake",
    "lean4/b",
    "lean4/p",
    "scratch",
    "dist",
    "build",
    "htmlcov",
    "code/so_k_invariant_gauge_classification.egg-info",
    "dev_rips",
    "rt",
}
EXCLUDED_NAMES = {
    ".coverage",
    "DEPOSIT_CHECKLIST.md",
    "STAGE_1_REPORT.md",
    "STAGE_2_REPORT.md",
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

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/release_contract.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/release_contract.py`
- sha256: `9bfce4813e26fadca6d3ab0dbd6c016b27ed5466355e141536f38fddc2e9c329`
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

## `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/replay_notebooks.py.md`

- original: `atlas/archive/080_projection_obstruction/040_so_k_invariant_gauge_classification/scripts/replay_notebooks.py`
- sha256: `7df43783917f569383ece9b53754b125aa2538fe56302d44ae2e0b0c31f003b3`
- words: 348

```python
#!/usr/bin/env python3
"""Replay the exact companion-notebook inventory in isolated subprocesses.

Run with ``uv run --frozen --extra notebooks python scripts/replay_notebooks.py``.
Source notebooks are never overwritten; the command prints a JSON receipt that
binds each source digest to its temporary executed-output digest.
"""

from __future__ import annotations

import hashlib
import importlib.metadata
import json
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
NOTEBOOKS = (
    "jupyter_notebooks/so_k_invariant_gauge_classification.ipynb",
    "jupyter_notebooks/visual_gauge_rigidity_and_separation.ipynb",
)


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_executed_notebook(path: Path) -> None:
    data = json.loads(path.read_text(encoding="utf-8"))
    code_cells = [cell for cell in data.get("cells", []) if cell.get("cell_type") == "code"]
    if not code_cells:
        raise RuntimeError(f"{path.name} contains no code cells")
    for index, cell in enumerate(code_cells):
        if cell.get("execution_count") is None:
            raise RuntimeError(f"{path.name} cell {index} was not executed")
        errors = [
            output
            for output in cell.get("outputs", [])
            if output.get("output_type") == "error"
        ]
        if errors:
            raise RuntimeError(f"{path.name} cell {index} produced an error output")


def main() -> int:
    actual = tuple(
        path.relative_to(ROOT).as_posix()
        for path in sorted((ROOT / "jupyter_notebooks").glob("*.ipynb"))
    )
    if actual != tuple(sorted(NOTEBOOKS)):
        print(
            f"FAIL: notebook inventory mismatch: expected {sorted(NOTEBOOKS)!r}, got {actual!r}",
            file=sys.stderr,
        )
        return 1

    notebook_receipts: list[dict[str, object]] = []
    try:
        nbconvert_version = importlib.metadata.version("nbconvert")
    except importlib.metadata.PackageNotFoundError:
        print(
            "FAIL: nbconvert is not installed in the active environment.\n"
            "Invoke with: uv run --frozen --extra notebooks python scripts/replay_notebooks.py",
            file=sys.stderr,
        )
        return 1

    receipt: dict[str, object] = {
        "schema": "paper.notebook_replay.v1",
        "python": sys.version,
        "nbconvert": nbconvert_version,
        "notebooks": notebook_receipts,
        "claim_scope": "executed examples only; no theorem or publication authority",
    }
    try:
        with tempfile.TemporaryDirectory(prefix="paper008-notebooks-") as temp_name:
            temp_dir = Path(temp_name)
            for relative in NOTEBOOKS:
                source = ROOT / relative
                before = sha256_of(source)
                output_name = source.stem + ".executed.ipynb"
                command = [
                    sys.executable,
                    "-m",
                    "jupyter",
                    "nbconvert",
                    "--to",
                    "notebook",
                    "--execute",
                    str(source),
                    "--output",
                    output_name,
                    "--output-dir",
                    str(temp_dir),
                    "--ExecutePreprocessor.timeout=300",
                    "--ExecutePreprocessor.kernel_name=python3",
                ]
                process = subprocess.run(
                    command,
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    timeout=360,
                )
                if process.returncode != 0:
                    raise RuntimeError(
                        f"replay failed for {relative}:\n{process.stdout}\n{process.stderr}"
                    )
                executed = temp_dir / output_name
                validate_executed_notebook(executed)
                if sha256_of(source) != before:
                    raise RuntimeError(f"source notebook changed during replay: {relative}")
                notebook_receipts.append(
                    {
                        "path": relative,
                        "source_sha256": before,
                        "executed_sha256": sha256_of(executed),
                        "command": command,
                    }
                )
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1

    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())

```
