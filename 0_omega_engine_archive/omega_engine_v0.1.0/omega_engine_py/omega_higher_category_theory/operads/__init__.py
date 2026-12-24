"""Operad shells for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
Mirrors ``omega_engine/crates/omega_higher_category_theory/src/operads/``.
Distinct from ``omega_category_theory.operad``.
"""

from .operad import Operad
from .nonsymmetric_operad import NonsymmetricOperad
from .colored_operad import ColoredOperad
from .infinity_operad import InfinityOperad
from .algebra_over_operad import AlgebraOverOperad
from .bimodule_over_operad import BimoduleOverOperad
from .little_cubes_operad import LittleCubesOperad
from .kosa_duality import KosaDuality

__all__ = [
    "Operad",
    "NonsymmetricOperad",
    "ColoredOperad",
    "InfinityOperad",
    "AlgebraOverOperad",
    "BimoduleOverOperad",
    "LittleCubesOperad",
    "KosaDuality",
]
