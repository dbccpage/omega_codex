"""
--- yaml
title: enriched_categories
file_name: enriched_categories.py
file_location: ~/anomalon/anomalon_kernel/domain/invariants/
status: Crystallized
invariance_level: Tier 5
logic_system: Enriched Category Theory
substrate: Python
---
"""

import abc
from typing import TypeVar, Generic, List, Dict, Tuple, Any, Optional

T = TypeVar('T')
U = TypeVar('U')

class MonoidalCategory(Generic[T], abc.ABC):
    """Abstract base class for a Monoidal Category V."""
    
    @abc.abstractmethod
    def tensor(self, a: T, b: T) -> T:
        """The tensor product operation (x)."""
        pass

    @abc.abstractmethod
    def identity(self) -> T:
        """The identity object/element (I)."""
        pass
        
    @abc.abstractmethod
    def leq(self, a: T, b: T) -> bool:
        """Partial order relation (<=) if V is a poset category (like Cost).
        For general enriched categories, this might compare hom-objects existentially, 
        but in Lawvere metric spaces, it's the numeric <=."""
        pass

class EnrichedCategory(Generic[U, T]):
    """A category enriched over V."""
    
    def __init__(self, objects: List[U], monoidal_category: MonoidalCategory[T]):
        self.objects = objects
        self.monoidal_category = monoidal_category
        # hom_objects stores Hom(A, B) -> v in V
        self.hom_objects: Dict[Tuple[U, U], T] = {}

    def set_hom(self, obj1: U, obj2: U, hom_obj: T):
        self.hom_objects[(obj1, obj2)] = hom_obj

    def get_hom(self, obj1: U, obj2: U) -> Optional[T]:
        return self.hom_objects.get((obj1, obj2), None)

    def check_composition_law(self, a: U, b: U, c: U) -> bool:
        """
        Verifies the enriched composition law:
        Hom(A, B) x Hom(B, C) -> Hom(A, C)
        
        In poset-enriched terms (like metric spaces):
        d(A, B) + d(B, C) >= d(A, C)  (Note the direction depends on the specific V)
        """
        hom_ab = self.get_hom(a, b)
        hom_bc = self.get_hom(b, c)
        hom_ac = self.get_hom(a, c)
        
        if hom_ab is None or hom_bc is None or hom_ac is None:
            return False
            
        composed = self.monoidal_category.tensor(hom_ab, hom_bc)
        
        # Check if composed maps to hom_ac (or is >= / <= depending on category)
        return self.monoidal_category.leq(hom_ac, composed)

# -----------------------------------------------------------------------------
# 1. Metric Spaces: Enriched over ([0, inf], >=, +)
# Note: Lawvere metric spaces use >= as the order implies "richer" structure 
# but effectively d(a,c) <= d(a,b) + d(b,c) implies d(a,c) is "better" or "closer".
# Here we stick to the standard triangle inequality d(a,c) <= d(a,b) + d(b,c).
# -----------------------------------------------------------------------------

class CostMonoidal(MonoidalCategory[float]):
    """V = [0, inf] with tensor = + and I = 0."""
    
    def tensor(self, a: float, b: float) -> float:
        return a + b
        
    def identity(self) -> float:
        return 0.0
        
    def leq(self, a: float, b: float) -> bool:
        # For standard metric spaces, 'a <= b' usually means 'a -> b' exists in the poset
        # if we view small distance as "more connected". 
        # Lawvere: Hom(a,b) is a number. Composition: d(a,b) + d(b,c) >= d(a,c).
        # So 'a' (target) <= 'b' (source). 
        # We return True if a <= b (standard numeric LEQ)
        return a <= b

class MetricSpace(EnrichedCategory[str, float]):
    def __init__(self, points: List[str], distances: Dict[Tuple[str, str], float]):
        super().__init__(points, CostMonoidal())
        for pair, dist in distances.items():
            self.set_hom(pair[0], pair[1], dist)
            
        # Ensure self-distance is 0 if not set
        for p in points:
            if self.get_hom(p, p) is None:
                self.set_hom(p, p, 0.0)

# -----------------------------------------------------------------------------
# 2. Probability: Markov Categories (Stohastic Matrices/Kernels)
# V = (StochasticMatrices, *, I)
# -----------------------------------------------------------------------------

class MarkovMonoidal(MonoidalCategory[Any]): # Using Any slightly loosely for matrices
    """Simplified V for Markov Chains."""
    
    def tensor(self, a: Any, b: Any) -> Any:
        # Chapman-Kolmogorov: P(A->C) = Sum_B P(A->B) * P(B->C)
        # Matrix multiplication
        return a @ b
        
    def identity(self) -> Any:
        # This is context dependent, usually Identity Matrix
        return 1.0 # scalar proxy for abstract 
        
    def leq(self, a: Any, b: Any) -> bool:
        # Equality for strict categories
        import numpy as np
        return np.allclose(a, b)

# -----------------------------------------------------------------------------
# 3. Vect-Enriched (Linear Algebra)
# -----------------------------------------------------------------------------
# Omitted for brevity in this crystallization, focusing on Metric/Cost logic.

