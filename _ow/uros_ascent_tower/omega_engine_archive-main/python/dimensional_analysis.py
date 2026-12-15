"""
--- yaml
title: dimensional_analysis
file_name: dimensional_analysis.py
file_location: ~/anomalon/anomalon_kernel/domain/verification/dimensional_analysis.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

---
title: dimensional_analysis
file_name: dimensional_analysis.py
file_location: anomalon_kernel/domain/verification/dimensional_analysis.py
status: Phase 1
invariance_level: Tier 2
logic_system: Dimensional Analysis / SI
substrate: Python / SymPy
description: |
  The Dimensional Gate (Path 7).
  Verifies that physical equations satisfy dimensional homogeneity.
  [M, L, T, Q, K] signature tracking.
---
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from typing import TypedDict, Any, Optional

try:
    import sympy
    from sympy import sympify
    from sympy.physics.units import mass, length, time, current, temperature, amount_of_substance, luminous_intensity
    from sympy.physics.units.systems import SI
    from sympy.parsing.sympy_parser import parse_expr, standard_transformations, implicit_multiplication_application
except ImportError:
    sympy = None

logger = logging.getLogger(__name__)


class DimensionalSignature(TypedDict):
    """Representing dimensions as powers of base units."""
    M: int # Mass
    L: int # Length
    T: int # Time
    Q: int # Electric Current
    K: int # Temperature
    N: int # Amount of Substance
    J: int # Luminous Intensity


@dataclass
class DimensionalCheckResult:
    """Result of a dimensional consistency check."""
    is_consistent: bool
    details: str
    lhs_dimensions: Optional[str] = None
    rhs_dimensions: Optional[str] = None


class DimensionalAnalyzer:
    """
    The Dimensional Gate.
    Analyzes code or equations for dimensional homogeneity.
    """

    def __init__(self):
        self._enabled = sympy is not None
        if not self._enabled:
            logger.warning("SymPy not installed. Dimensional analysis disabled.")

    def check_homogeneity(self, equation: str) -> DimensionalCheckResult:
        """
        Check if an equation string (lhs = rhs) is dimensionally consistent.
        
        Example: "E = m * c**2" -> Consistent (Energy)
        """
        if not self._enabled:
            return DimensionalCheckResult(True, "Skipped (No SymPy)")

        try:
            if "=" not in equation:
                 return DimensionalCheckResult(False, "Not an equation (missing '=')")
            
            lhs_str, rhs_str = equation.split("=", 1)
            
            # Context for parsing units
            # We need to define symbols for common physical constants/variables
            # heuristic map
            context = {
                'm': mass,
                'M': mass,
                'l': length,
                'L': length,
                'x': length,
                'r': length,
                't': time,
                'T': time,
                'v': length/time,
                'a': length/time**2,
                'F': mass*length/time**2,
                'E': mass*length**2/time**2,
                'c': length/time, # speed of light
                'g': length/time**2,
                'G': length**3 / (mass * time**2), # Gravitational constant
                'h': mass*length**2/time, # Planck constant
                'hbar': mass*length**2/time,
                'k': mass*length**2/(time**2 * temperature), # Boltzmann
                'rho': mass/length**3
            }
            
            transformations = (standard_transformations + (implicit_multiplication_application,))
            
            try:
                lhs_expr = parse_expr(lhs_str, local_dict=context, transformations=transformations)
                rhs_expr = parse_expr(rhs_str, local_dict=context, transformations=transformations)
            except Exception as e:
                return DimensionalCheckResult(False, f"Parsing error: {e}")

            # Get dimensions
            from sympy.physics.units import Dimension
            from sympy.physics.units.util import quantity_simplify # Not needed for Dimensions
            
            # Helper to extract dimension
            def get_dim(expr):
                if isinstance(expr, Dimension):
                    return expr
                try:
                    return Dimension(expr)
                except:
                    return expr

            lhs_dim = get_dim(lhs_expr)
            rhs_dim = get_dim(rhs_expr)
            
            consistent = (lhs_dim == rhs_dim)
            details = "Dimensions match" if consistent else "Dimensions mismatch"
            
            # Special case: check if one side is zero (dimensionless 0 often matches anything in limited contexts, but strictly no)
            # But in physics E - m c^2 = 0 is valid.
            # Here we are checking LHS = RHS.
            
            return DimensionalCheckResult(consistent, details, str(lhs_dim), str(rhs_dim))

        except Exception as e:
            logger.exception("Dimensional check failed")
            return DimensionalCheckResult(False, f"Analysis error: {str(e)}")
