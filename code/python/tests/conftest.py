"""Pytest fixtures and configuration for WDP test suite."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import pytest

_TESTS_DIR = Path(__file__).resolve().parent
_CODE_DIR = _TESTS_DIR.parent
_SRC_DIR = _CODE_DIR / "src"

for p in [str(_SRC_DIR), str(_CODE_DIR)]:
    if p not in sys.path:
        sys.path.insert(0, p)


@pytest.fixture
def triangle_complex():
    """A single oriented filled triangle (0, 1, 2)."""
    from wdp.cochains import FiniteComplex
    return FiniteComplex(
        vertices=(0, 1, 2),
        edges=((0, 1), (1, 2), (0, 2)),
        faces=((0, 1, 2),),
    )


@pytest.fixture
def tetrahedron_complex():
    """An oriented 3-simplex (tetrahedron) with 4 vertices, 6 edges, 4 faces, 1 3-cell."""
    from wdp.cochains import FiniteComplex
    return FiniteComplex(
        vertices=(0, 1, 2, 3),
        edges=((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)),
        faces=((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)),
        tetrahedra=((0, 1, 2, 3),),
    )


@pytest.fixture
def square_complex():
    """A 4-vertex square with 4 edges and 2 triangulated faces."""
    from wdp.cochains import FiniteComplex
    return FiniteComplex(
        vertices=(0, 1, 2, 3),
        edges=((0, 1), (1, 2), (2, 3), (0, 3), (0, 2)),
        faces=((0, 1, 2), (0, 2, 3)),
    )
