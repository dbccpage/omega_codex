"""Geometric carrier for the boundary-filling and gluing witnesses.

Vertices ``(0, 1, 2)`` and the oriented triangle edges are the shared carrier.
The filling witness holds on the counting inner product of vertex preparations.
The gluing witness holds on rational edge cochains, positive weights, and the
coboundary. Those are different terms, so this module states no claim.

AuthorityEffect: None.
"""

from __future__ import annotations

VERTICES_K: tuple[int, int, int] = (0, 1, 2)
EDGES_K: tuple[tuple[int, int], ...] = ((0, 1), (1, 2), (2, 0))
FACE_K: tuple[int, int, int] = (0, 1, 2)

VERTEX_ATTACHED: int = 3
EDGES_ATTACHED: tuple[tuple[int, int], ...] = ((0, 3), (3, 1))
EDGES_EXTENDED: tuple[tuple[int, int], ...] = EDGES_K + EDGES_ATTACHED
VERTICES_EXTENDED: tuple[int, int, int, int] = VERTICES_K + (VERTEX_ATTACHED,)
FACE_ATTACHED: tuple[int, int, int] = (0, 1, 3)

SOURCE_REVISION: str = "c216f621531ccee9e616b44c738758c76a24adf9"
IMPLEMENTATION_BASE: str = "b22e001fd996014edbd541f32450516130f83bb3"
ATLAS_PACKET: str = (
    "No Atlas SQLite database was present under omega_engine_applications/omega_codex_apps/codex_search or ops/atlas. "
    "The packet substitute is the git blob of the named review at "
    "c216f621531ccee9e616b44c738758c76a24adf9, which matches this worktree."
)
