"""
--- yaml
title: kernels
file_name: kernels.py
file_location: ~/anomalon/anomalon_kernel/domain/rules/kernels.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from typing import Final

import anomalon_kernels

__all__ = [
    "LAMBDA_003_ID",
    "LAMBDA_004_ID",
    "MAX_EXPRESSION_LENGTH",
    "lambda_003_differentiate",
    "lambda_004_integrate",
]

# Tier 0 Constants
LAMBDA_003_ID: Final[str] = "Lambda_diff"
LAMBDA_004_ID: Final[str] = "Lambda_integral"

# Expression entropy bound: prevents DoS via pathologically long inputs.
# Derived from: max token budget (4096) / avg chars per token (4) = 1024, rounded.
MAX_EXPRESSION_LENGTH: Final[int] = 1000


def lambda_003_differentiate(expression: str, variable: str = "x") -> str:
    """Lambda 003: Structural Differentiation.

    Input: Mathematical expression (str)
    Output: Derivative (str)
    Hardness: Diamond (Rust-backed)
    """
    # Pre-validation (Tier 0 Gate)
    if not expression or len(expression) > MAX_EXPRESSION_LENGTH:
        raise ValueError(f"Expression violates entropy bounds (max {MAX_EXPRESSION_LENGTH} chars)")

    return anomalon_kernels.lambda_003_diff(expression, variable)


def lambda_004_integrate(expression: str, variable: str = "x") -> str:
    """
    Lambda 004: Structural Integration.
    Input: Mathematical expression (str)
    Output: Antiderivative (str) or fallback message.
    """
    return anomalon_kernels.lambda_004_integrate(expression, variable)
