"""Higher-category best-effort shells (AuthorityEffect: None)."""

from .two_category import TwoCategory
from .bicategory import Bicategory
from .tricategory import Tricategory
from .tetracategory import Tetracategory
from .omega_category import OmegaCategory
from .weak_omega_category import WeakOmegaCategory
from .infinity_category import InfinityCategory
from .infinity_groupoid import InfinityGroupoid
from .infinity_functor import InfinityFunctor
from .infinity_natural_transformation import InfinityNaturalTransformation
from .opposite_infinity_category import OppositeInfinityCategory
from .join import Join
from .slice_infinity_category import SliceInfinityCategory

__all__ = [
    "TwoCategory",
    "Bicategory",
    "Tricategory",
    "Tetracategory",
    "OmegaCategory",
    "WeakOmegaCategory",
    "InfinityCategory",
    "InfinityGroupoid",
    "InfinityFunctor",
    "InfinityNaturalTransformation",
    "OppositeInfinityCategory",
    "Join",
    "SliceInfinityCategory",
]
