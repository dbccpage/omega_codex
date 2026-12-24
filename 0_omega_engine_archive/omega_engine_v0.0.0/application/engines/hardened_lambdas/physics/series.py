"""
--- yaml
title: series
file_name: series.py
file_location: anomalon_kernel/application/engines/hardened_lambdas/physics/series.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from dataclasses import dataclass
from typing import Final, Protocol

import anomalon_series_analysis

__all__ = [
    "LAMBDA_001_ID",
    "LAMBDA_002_ID",
    "SeriesResult",
    "lambda_001_power_series",
    "lambda_002_integral_test",
]

# Tier 1 Constants
LAMBDA_001_ID: Final[str] = "Lambda_power_series"
LAMBDA_002_ID: Final[str] = "Lambda_integral_test"


class RustLambdaResult(Protocol):
    """Protocol for Rust-side HardenedLambdaResult.

    Defines the expected interface from PyO3 bindings.
    """

    is_success: bool
    value: float | None
    error: str | None


@dataclass
class SeriesResult:
    """Python-side adapter for HardenedLambdaResult."""

    is_success: bool
    value: float | None
    error: str | None

    @classmethod
    def from_rust(cls, rust_result: RustLambdaResult) -> "SeriesResult":
        """Convert Rust result to Python dataclass.

        Args:
            rust_result: Instance conforming to RustLambdaResult protocol.

        Returns:
            SeriesResult with copied fields.
        """
        return cls(
            is_success=rust_result.is_success,
            value=rust_result.value,
            error=rust_result.error,
        )


def lambda_001_power_series(coeffs: list[float]) -> SeriesResult:
    """Lambda 001: Power Series Analysis.

    Input: Sequence of coefficients (list[float])
    Output: Radius of convergence (SeriesResult)
    Hardness: Diamond (Rust-backed)
    """
    raw_result = anomalon_series_analysis.lambda_001_power_series(coeffs)
    return SeriesResult.from_rust(raw_result)


def lambda_002_integral_test(terms: list[float]) -> SeriesResult:
    """Lambda 002: Integral Test Invariant.

    Input: Sequence of terms (list[float])
    Output: Approximate integral 'energy' (SeriesResult)
    Hardness: Diamond (Rust-backed)
    """
    raw_result = anomalon_series_analysis.lambda_002_integral_test(terms)
    return SeriesResult.from_rust(raw_result)
