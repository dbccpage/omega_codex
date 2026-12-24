"""Model category shells for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
Mirrors ``omega_engine/crates/omega_higher_category_theory/src/model_category/``.
"""

from .model_category import ModelCategory
from .cofibration import Cofibration
from .fibration import Fibration
from .weak_equivalence import WeakEquivalence
from .homotopy_category import HomotopyCategory
from .derived_functor import DerivedFunctor
from .quillen_adjunction import QuillenAdjunction
from .quillen_equivalence import QuillenEquivalence
from .cofibrant_replacement import CofibrantReplacement
from .fibrant_replacement import FibrantReplacement
from .simplicial_model_category import SimplicialModelCategory
from .monoidal_model_category import MonoidalModelCategory
from .combinatorial_model_category import CombinatorialModelCategory
from .bousfield_localization import BousfieldLocalization

__all__ = [
    "ModelCategory",
    "Cofibration",
    "Fibration",
    "WeakEquivalence",
    "HomotopyCategory",
    "DerivedFunctor",
    "QuillenAdjunction",
    "QuillenEquivalence",
    "CofibrantReplacement",
    "FibrantReplacement",
    "SimplicialModelCategory",
    "MonoidalModelCategory",
    "CombinatorialModelCategory",
    "BousfieldLocalization",
]
