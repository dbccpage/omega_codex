# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

from __future__ import annotations
from typing import Any, Sequence

from omega_engine_majorana.core.gf2_matrix import GF2Matrix
from omega_engine_majorana.core.gf2_schema import mod2
from omega_engine_majorana.carriers.parity_carrier import MajoranaParityCarrier


from omega_engine_majorana.adapters.graph_to_complex import GraphToComplexAdapter


# ----------------------------------------------------------------------
# Predefined Toy Parity-Check Graphs and Readout Mismatch Schedules
# ----------------------------------------------------------------------

def get_triangle_complex() -> GraphToComplexAdapter:
    """Triangle graph: 3 vertices, 3 edges, 1 face (3-cycle).

    Vertices: 0, 1, 2
    Edges: 0:(0,1), 1:(1,2), 2:(2,0)
    Face 0: Edges [0, 1, 2]
    """
    vertices = [0, 1, 2]
    edges = [(0, 1), (1, 2), (2, 0)]
    faces = [[0, 1, 2]]
    return GraphToComplexAdapter(vertices, edges, faces)


def get_plaquette_complex() -> GraphToComplexAdapter:
    """Square plaquette graph: 4 vertices, 4 edges, 1 face (4-cycle).

    Vertices: 0, 1, 2, 3
    Edges: 0:(0,1), 1:(1,2), 2:(2,3), 3:(3,0)
    Face 0: Edges [0, 1, 2, 3]
    """
    vertices = [0, 1, 2, 3]
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    faces = [[0, 1, 2, 3]]
    return GraphToComplexAdapter(vertices, edges, faces)


def get_prism_complex() -> GraphToComplexAdapter:
    """Prism complex: 6 vertices, 9 edges, 5 faces.

    Two triangular plaquettes linked by 3 side edges.
    Vertices:
      Plaquette 1: 0, 1, 2
      Plaquette 2: 3, 4, 5
    Edges:
      Plaquette 1: 0:(0,1), 1:(1,2), 2:(2,0)
      Plaquette 2: 3:(3,4), 4:(4,5), 5:(5,3)
      Links:       6:(0,3), 7:(1,4), 8:(2,5)
    Faces:
      Plaquette 1: [0, 1, 2]
      Plaquette 2: [3, 4, 5]
      Side 1 (0-1-4-3): [0, 7, 3, 6]
      Side 2 (1-2-5-4): [1, 8, 4, 7]
      Side 3 (2-0-3-5): [2, 6, 5, 8]
    """
    vertices = [0, 1, 2, 3, 4, 5]
    edges = [
        (0, 1), (1, 2), (2, 0),  # Plaquette 1 edges (0, 1, 2)
        (3, 4), (4, 5), (5, 3),  # Plaquette 2 edges (3, 4, 5)
        (0, 3), (1, 4), (2, 5),  # Linking edges       (6, 7, 8)
    ]
    faces = [
        [0, 1, 2],        # Plaquette 1 face
        [3, 4, 5],        # Plaquette 2 face
        [0, 7, 3, 6],     # Side 1
        [1, 8, 4, 7],     # Side 2
        [2, 6, 5, 8],     # Side 3
    ]
    return GraphToComplexAdapter(vertices, edges, faces)


def get_line_wire_complex() -> GraphToComplexAdapter:
    """Line wire graph: 3 vertices, 2 edges, 0 faces.

    Vertices: 0, 1, 2
    Edges: 0:(0,1), 1:(1,2)
    Faces: None
    """
    vertices = [0, 1, 2]
    edges = [(0, 1), (1, 2)]
    faces: list[list[int]] = []
    return GraphToComplexAdapter(vertices, edges, faces)


def get_t_junction_complex() -> GraphToComplexAdapter:
    """T-junction graph: 4 vertices, 3 edges, 0 faces.

    Vertex 1 is the branching junction.
    Vertices: 0, 1, 2, 3
    Edges: 0:(0,1), 1:(1,2), 2:(1,3)
    Faces: None
    """
    vertices = [0, 1, 2, 3]
    edges = [(0, 1), (1, 2), (1, 3)]
    faces: list[list[int]] = []
    return GraphToComplexAdapter(vertices, edges, faces)


def get_measurement_loop_complex() -> GraphToComplexAdapter:
    """Measurement loop graph: 4 vertices, 4 edges, 1 face (4-cycle).

    Vertices: 0, 1, 2, 3
    Edges: 0:(0,1), 1:(1,2), 2:(2,3), 3:(3,0)
    Faces: 0:[0, 1, 2, 3]
    """
    vertices = [0, 1, 2, 3]
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    faces = [[0, 1, 2, 3]]
    return GraphToComplexAdapter(vertices, edges, faces)


def get_two_island_parity_box_complex() -> GraphToComplexAdapter:
    """Two-island parity box: 4 vertices, 3 edges, 0 faces.

    Two isolated islands connected by a central junction edge.
    Vertices: 0, 1, 2, 3
    Edges: 0:(0,1) [island 1], 1:(2,3) [island 2], 2:(1,2) [bridge]
    Faces: None
    """
    vertices = [0, 1, 2, 3]
    edges = [(0, 1), (2, 3), (1, 2)]
    faces: list[list[int]] = []
    return GraphToComplexAdapter(vertices, edges, faces)


def get_braid_like_square_move_complex() -> GraphToComplexAdapter:
    """Braid-like square move (2x3 grid): 6 vertices, 7 edges, 2 faces.

    Vertices: 0, 1, 2 (top row), 3, 4, 5 (bottom row).
    Edges:
      Horizontal: 0:(0,1), 1:(1,2), 2:(3,4), 3:(4,5)
      Vertical:   4:(0,3), 5:(1,4), 6:(2,5)
    Faces:
      Square 1: [0, 5, 2, 4]
      Square 2: [1, 6, 3, 5]
    """
    vertices = [0, 1, 2, 3, 4, 5]
    edges = [
        (0, 1), (1, 2),  # Top horizontal (0, 1)
        (3, 4), (4, 5),  # Bottom horizontal (2, 3)
        (0, 3), (1, 4), (2, 5),  # Vertical linking (4, 5, 6)
    ]
    faces = [
        [0, 5, 2, 4],  # Left square face
        [1, 6, 3, 5],  # Right square face
    ]
    return GraphToComplexAdapter(vertices, edges, faces)

