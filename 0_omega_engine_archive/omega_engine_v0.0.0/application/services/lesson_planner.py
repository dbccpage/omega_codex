"""
--- yaml
title: lesson_planner
file_name: lesson_planner.py
file_location: ~/anomalon/anomalon_kernel/application/services/lesson_planner.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Anomalon Lesson Engine: The Resonance Planner.

Navigates the Pedagogy Manifold based on Simplex Coordinate Distance.
Uses the Hunger–Fear–Desire simplex to select the Atom of Distinction that
provides the most resonance with the least entropy (Lambda_structpredict L168).

Reference: .anomalon/canonical_documents/LAMBDA_ENGINE_OVERVIEW.md
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from anomalon_kernel.domain.education.models import StudentState

# Default stable point: "Understanding" attractor (Diamond Hardness band)
DEFAULT_UNDERSTANDING_TARGET = (0.33, 0.33, 0.34)
FEAR_SPIKE_THRESHOLD = 0.7
STUDENT_FEAR_SKIP_THRESHOLD = 0.5


def _repo_root() -> Path:
    p = Path(__file__).resolve()
    for _ in range(3):  # backend/engines/lesson_planner.py -> repo root
        p = p.parent
    return p


def _universal_basis_dir() -> Path:
    return _repo_root() / ".anomalon" / "cognition" / "universal_basis"


def load_basis_manifest() -> dict[str, Any] | None:
    """Load the central basis registry (domain → path, tier). Returns None if missing."""
    path = _repo_root() / ".anomalon" / "cognition" / "universal_basis" / "basis_manifest.json"
    if not path.is_file():
        return None
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, json.JSONDecodeError):
        return None


class LessonPlanner:
    """Manifold Navigator: selects the next pedagogical atom by simplex distance.

    Treats the student's mind as a vector in the simplex and selects the atom
    that pulls toward the Understanding attractor (Diamond Hardness), subject
    to fear-spike avoidance unless Tier-15 override.
    """

    def __init__(self, manifold_graph: dict[str, Any] | None = None):
        self.manifold = manifold_graph or {}
        self.understanding_target = StudentState(*DEFAULT_UNDERSTANDING_TARGET)

    def select_next_atom(
        self,
        student_state: StudentState,
        available_atoms: list[dict[str, Any]],
    ) -> dict[str, Any] | None:
        """Select the atom that minimizes distance to Understanding.

        Uses L168 logic: find the atom that pulls the student toward the
        Understanding attractor. Skips atoms that spike Fear (>0.7) when
        the student's fear is already high (>0.5), unless Tier-15 override.
        """
        best_atom: dict[str, Any] | None = None
        min_distance = float("inf")

        for atom in available_atoms:
            props = atom.get("properties") or {}
            coords = props.get("simplex_coordinates")
            if not coords or not isinstance(coords, dict):
                continue
            try:
                atom_vector = StudentState(
                    hunger=float(coords.get("hunger", 0.33)),
                    fear=float(coords.get("fear", 0.33)),
                    desire=float(coords.get("desire", 0.34)),
                )
            except (TypeError, ValueError):
                continue

            dist = atom_vector.distance_to(self.understanding_target)

            # Avoid fear spike unless Tier-15 override
            tier = atom.get("tier", 0)
            if (
                atom_vector.fear > FEAR_SPIKE_THRESHOLD
                and student_state.fear > STUDENT_FEAR_SKIP_THRESHOLD
                and tier < 15
            ):
                continue

            if dist < min_distance:
                min_distance = dist
                best_atom = atom

        return best_atom


def load_atoms_from_basis(
    basis_dir: Path | None = None,
    *,
    include_simplex_only: bool = False,
    use_manifest: bool = False,
) -> list[dict[str, Any]]:
    """Load basis vectors (atoms) from universal_basis JSONL files.

    If use_manifest is True, only reads paths listed in basis_manifest.json
    basis_registry (no guessing). Otherwise discovers via basis_*.jsonl glob.
    If include_simplex_only is True, only returns atoms that have
    properties.simplex_coordinates.
    """
    base = basis_dir or _universal_basis_dir()
    if not base.is_dir():
        return []
    if use_manifest:
        manifest = load_basis_manifest()
        if not manifest:
            use_manifest = False
    paths_to_read: list[Path] = []
    if use_manifest:
        repo = _repo_root()
        for entry in manifest.get("basis_registry", []):
            p = entry.get("path")
            if p:
                full = repo / p
                if full.is_file():
                    paths_to_read.append(full)
    if not paths_to_read:
        paths_to_read = sorted(base.glob("basis_*.jsonl"))
    atoms: list[dict[str, Any]] = []
    for path in paths_to_read:
        try:
            with open(path, encoding="utf-8") as f:
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        obj = json.loads(line)
                    except json.JSONDecodeError:
                        continue
                    if include_simplex_only:
                        props = obj.get("properties") or {}
                        if "simplex_coordinates" not in props:
                            continue
                    atoms.append(obj)
        except OSError:
            continue
    return atoms


def load_manifold() -> dict[str, Any] | None:
    """Load the manifold adjacency graph (CW or codex) for navigation."""
    try:
        from anomalon_kernel.application.services.verification.sbe_audit import load_cw_manifold

        return load_cw_manifold()
    except ImportError:
        path = _repo_root() / ".anomalon" / "cognition" / "manifold_adjacency_graph.json"
        if path.is_file():
            with open(path, encoding="utf-8") as f:
                return json.load(f)
        return None


if __name__ == "__main__":
    # First Simplex-Optimized run: load epistemology + news ontologies, pick next atom
    basis_dir = _universal_basis_dir()
    atoms = load_atoms_from_basis(basis_dir, include_simplex_only=True)
    manifold: dict[str, Any] | None = None
    try:
        manifold = load_manifold()
    except Exception:  # noqa: BLE001
        manifold_path = _repo_root() / ".anomalon" / "cognition" / "manifold_adjacency_graph.json"
        if manifold_path.is_file():
            with open(manifold_path, encoding="utf-8") as f:
                manifold = json.load(f)

    planner = LessonPlanner(manifold_graph=manifold)
    student = StudentState(hunger=0.5, fear=0.2, desire=0.3)

    next_atom = planner.select_next_atom(student, atoms)
    if next_atom:
        print("Next atom:", next_atom.get("label"), next_atom.get("uid"))
    else:
        print("No atom selected (no simplex-coordinate atoms in basis, or all skipped).")
        print("Add basis_epistemology.jsonl and basis_news.jsonl for ontology seeds.")
    print("Atoms with simplex_coordinates:", len(atoms))
