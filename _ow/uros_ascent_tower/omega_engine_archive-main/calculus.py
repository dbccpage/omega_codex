"""
--- yaml
title: calculus
file_name: calculus.py
file_location: ~/anomalon/anomalon_kernel/application/services/calculus.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import logging

from sympy import SympifyError, cos, diff, exp, integrate, sin, symbols, sympify

logger = logging.getLogger(__name__)


class CalculusEngine:
    def __init__(self):
        self.x = symbols('x')
        self.context = {'x': self.x, 'diff': diff, 'integrate': integrate, 'sin': sin, 'cos': cos, 'exp': exp}

    def solve(self, expression: str) -> str:
        try:
            expr = sympify(expression)
            return str(expr)
        except (SympifyError, TypeError, ValueError) as e:
            logger.warning("Failed to parse expression %r: %s", expression, e)
            return f"Error: {e}"
