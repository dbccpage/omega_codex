"""
--- yaml
title: basis_loader
file_name: basis_loader.py
file_location: ~/anomalon/anomalon_kernel/application/services/cognition/basis_loader.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

BasisLoader: dynamic load of Universal Basis JSON-L into a KnowledgeGraph.

Tier 0 operation: pure Python (json, Path). No LLM. Scans .anomalon/cognition/
universal_basis/ via basis_manifest.json or basis_*.jsonl glob. Optimized for
lookup by uid and by simplex_coordinates (nearest-neighbor in simplex space).

Reference: .anomalon/canonical_documents/LAMBDA_ENGINE_OVERVIEW.md
"""

from __future__ import annotations

import json
import math
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

try:
    from scipy.spatial import KDTree as _SimplexKDTree  # type: ignore[import-untyped]
except ImportError:
    _SimplexKDTree = None  # type: ignore[misc, assignment]


def _repo_root() -> Path:
    p = Path(__file__).resolve()
    for _ in range(4):  # backend/engines/cognition/basis_loader.py -> repo root
        p = p.parent
    return p


DEFAULT_BASIS_DIR = _repo_root() / ".anomalon" / "cognition" / "universal_basis"
MANIFEST_FILENAME = "basis_manifest.json"


@dataclass
class KnowledgeGraph:
    """In-memory graph of basis vectors for rapid lookup.

    - by_uid: direct lookup by vector uid
    - atoms_with_simplex: list of atoms that have simplex_coordinates (for
      resonance / lesson planning). Enables cross-domain routing (e.g. Math → Philosophy).
    - _simplex_points: (h, f, d) tuples for nearest-neighbor (Tier 0 index).
    - _simplex_kdtree: optional scipy.spatial.KDTree over _simplex_points when available.
    """

    by_uid: dict[str, dict[str, Any]] = field(default_factory=dict)
    atoms_with_simplex: list[dict[str, Any]] = field(default_factory=list)
    domains_loaded: list[str] = field(default_factory=list)
    _simplex_points: list[tuple[float, float, float]] = field(default_factory=list, repr=False)
    _simplex_kdtree: Any = field(default=None, repr=False)

    def get(self, uid: str) -> dict[str, Any] | None:
        return self.by_uid.get(uid)

    def get_atoms_with_simplex(self) -> list[dict[str, Any]]:
        return list(self.atoms_with_simplex)

    def nearest_atom(
        self,
        hunger: float,
        fear: float,
        desire: float,
    ) -> tuple[dict[str, Any] | None, float]:
        """Tier 0: nearest atom in simplex space by Euclidean distance.

        Returns (atom, distance). atom is None if no atoms have simplex_coordinates.
        Uses KDTree when scipy is available, else linear scan.
        """
        if not self.atoms_with_simplex or not self._simplex_points:
            return (None, float("inf"))
        point = (hunger, fear, desire)
        if _SimplexKDTree is not None and self._simplex_kdtree is not None:
            dist, idx = self._simplex_kdtree.query(point, k=1)
            return (self.atoms_with_simplex[idx], float(dist))
        min_dist = float("inf")
        best_idx = 0
        for i, pt in enumerate(self._simplex_points):
            d = math.sqrt((point[0] - pt[0]) ** 2 + (point[1] - pt[1]) ** 2 + (point[2] - pt[2]) ** 2)
            if d < min_dist:
                min_dist = d
                best_idx = i
        return (self.atoms_with_simplex[best_idx], min_dist)


class BasisLoader:
    """Loads the Universal Basis (30+ topic Topos) from JSON-L files.

    Uses basis_manifest.json when present, then auto-discovers any additional
    basis_*.jsonl in the directory so new domains (e.g. basis_music.jsonl)
    are included without code changes.
    """

    def __init__(self, basis_dir: Path | None = None):
        self.basis_dir = Path(basis_dir) if basis_dir else DEFAULT_BASIS_DIR
        self._manifest: dict[str, Any] | None = None
        self._graph: KnowledgeGraph | None = None

    def load_manifest(self) -> dict[str, Any] | None:
        """Read basis_manifest.json. Returns None if missing or invalid."""
        path = self.basis_dir / MANIFEST_FILENAME
        if not path.is_file():
            return None
        try:
            with open(path, encoding="utf-8") as f:
                self._manifest = json.load(f)
            return self._manifest
        except (OSError, json.JSONDecodeError):
            return None

    def load_all(self) -> KnowledgeGraph:
        """Load all basis JSON-L files into an in-memory KnowledgeGraph.
        Dynamic: any basis_*.jsonl in the directory is included.
        """
        repo = _repo_root()
        paths: list[Path] = []
        manifest = self.load_manifest()
        seen_names: set[str] = set()
        if manifest:
            for entry in manifest.get("basis_registry", []):
                p = entry.get("path")
                if p:
                    full = repo
                    for part in p.replace("\\", "/").strip("/").split("/"):
                        full = full / part
                    if full.is_file() and full.name not in seen_names:
                        paths.append(full)
                        seen_names.add(full.name)
        if self.basis_dir.is_dir():
            for f in sorted(self.basis_dir.glob("basis_*.jsonl")):
                if f.name not in seen_names:
                    paths.append(f)
                    seen_names.add(f.name)
        by_uid: dict[str, dict[str, Any]] = {}
        atoms_with_simplex: list[dict[str, Any]] = []
        simplex_points: list[tuple[float, float, float]] = []
        domains_loaded: list[str] = []
        for path in paths:
            domain = path.stem.replace("basis_", "") if path.stem.startswith("basis_") else path.stem
            if domain not in domains_loaded:
                domains_loaded.append(domain)
            try:
                with open(path, encoding="utf-8") as fp:
                    for line in fp:
                        line = line.strip()
                        if not line:
                            continue
                        try:
                            obj = json.loads(line)
                        except json.JSONDecodeError:
                            continue
                        uid = obj.get("uid")
                        if uid:
                            by_uid[uid] = obj
                        props = obj.get("properties") or {}
                        coords = props.get("simplex_coordinates")
                        if isinstance(coords, dict):
                            atoms_with_simplex.append(obj)
                            try:
                                h = float(coords.get("hunger", 0.33))
                                f = float(coords.get("fear", 0.33))
                                d = float(coords.get("desire", 0.34))
                            except (TypeError, ValueError):
                                h, f, d = 0.33, 0.33, 0.34
                            simplex_points.append((h, f, d))
            except OSError:
                continue
        simplex_kdtree = None
        if _SimplexKDTree is not None and simplex_points:
            simplex_kdtree = _SimplexKDTree(simplex_points)
        self._graph = KnowledgeGraph(
            by_uid=by_uid,
            atoms_with_simplex=atoms_with_simplex,
            domains_loaded=sorted(domains_loaded),
            _simplex_points=simplex_points,
            _simplex_kdtree=simplex_kdtree,
        )
        return self._graph

    def get_graph(self) -> KnowledgeGraph | None:
        """Return the loaded graph; call load_all() first if needed."""
        return self._graph
