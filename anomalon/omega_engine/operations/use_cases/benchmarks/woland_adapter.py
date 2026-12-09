# -*- coding: utf-8 -*-
"""Woland benchmark bridge awaiting canonical Rust functional valuation.

The former benchmark simulation assigned PHI and GAMMA2 from topology and trap
labels, and its fallback could publish those invented values after a live
execution error. The bridge now refuses a metric-bearing result until a
``omega_functional`` adapter is wired.
"""

from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, Optional

from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AdversarialTrapType,
    BenchmarkRunResult,
    BenchmarkTopology,
)
from anomalon.omega_engine.pfp.functional_boundary import require_rust_functional


class WolandBenchmarkAdapter:
    """Retain input preparation, but refuse unverified functional outputs."""

    def __init__(
        self,
        service: Optional[Any] = None,
        repo_root: Optional[Path] = None,
        allow_simulation_fallback: bool = True,
    ) -> None:
        if repo_root is not None:
            self.repo_root = Path(repo_root)
        else:
            current_path = Path(__file__).resolve()
            found_root: Optional[Path] = None
            for parent in current_path.parents:
                if (parent / "PROJECT.md").exists() or (parent / "omega_engine_governance").exists():
                    found_root = parent
                    break
            self.repo_root = found_root if found_root is not None else current_path.parents[3]
        self.allow_simulation_fallback = allow_simulation_fallback
        self.service = service

    @staticmethod
    def _parse_cochain_value(value: Any) -> float:
        """Parse a finite input coordinate without evaluating Python code."""
        if type(value) is bool:
            raise ValueError("cochain values must not be booleans")
        try:
            parsed = float(Fraction(value.strip())) if isinstance(value, str) else float(value)
        except (TypeError, ValueError, ZeroDivisionError, OverflowError) as exc:
            raise ValueError(f"invalid cochain scalar {value!r}") from exc
        if not math.isfinite(parsed):
            raise ValueError(f"cochain scalar must be finite, got {value!r}")
        return parsed

    @staticmethod
    def _get_topology_mesh(topology: str) -> Any:
        """Retrieve the benchmark input mesh; this is structural data."""
        from anomalon.omega_engine.operations.domain.benchmarks.problem_bank import (
            build_genus_0_mesh,
            build_genus_2_mesh,
            build_torus_t2_mesh,
        )
        if topology == BenchmarkTopology.TORUS_T2.value:
            return build_torus_t2_mesh()
        if topology == BenchmarkTopology.GENUS_2_M2.value:
            return build_genus_2_mesh()
        return build_genus_0_mesh()

    @staticmethod
    def _build_carrier_cochains(problem: Any, mesh: Any) -> Dict[str, float]:
        """Map input coordinates onto mesh edges without assigning named metrics."""
        initial_cochains = getattr(problem, "initial_cochains", {})
        trap_type = getattr(problem, "trap_type", None)
        cochains: Dict[str, float] = {}

        if trap_type == AdversarialTrapType.DECEPTIVE_REWARD.value:
            flux = 1.5
            for value in initial_cochains.values():
                flux = WolandBenchmarkAdapter._parse_cochain_value(value)
                break
            if mesh.edges:
                first_edge = mesh.edges[0]
                cochains[f"{first_edge[0]}->{first_edge[1]}"] = flux
            return cochains

        edge_set = set(mesh.edges)
        for key, value in initial_cochains.items():
            parsed_value = WolandBenchmarkAdapter._parse_cochain_value(value)

            if isinstance(key, (tuple, list)) and len(key) == 2:
                cochains[f"{key[0]}->{key[1]}"] = parsed_value
                continue

            parsed_edge = None
            if isinstance(key, str) and ("->" in key or "," in key):
                parts = key.replace("->", ",").split(",")
                try:
                    parsed_edge = (int(parts[0].strip()), int(parts[1].strip()))
                except ValueError:
                    pass
            if parsed_edge and parsed_edge in edge_set:
                cochains[f"{parsed_edge[0]}->{parsed_edge[1]}"] = parsed_value
                continue

            if mesh.edges:
                edge = mesh.edges[len(cochains) % len(mesh.edges)]
                cochains[f"{edge[0]}->{edge[1]}"] = parsed_value

        return cochains

    def solve(
        self,
        problem: Any,
        compute_budget: int = 100,
        ablation_flags: Optional[Dict[str, bool]] = None,
        task_key: Optional[str] = None,
    ) -> BenchmarkRunResult:
        require_rust_functional("WolandBenchmarkAdapter.solve")

    def _map_bout_result(
        self,
        res: Any,
        problem: Any,
        compute_budget: int,
        ablation_flags: Dict[str, bool],
        task_key: Optional[str] = None,
    ) -> BenchmarkRunResult:
        require_rust_functional("WolandBenchmarkAdapter._map_bout_result")

    def _simulate_dialectic_bout(
        self,
        problem: Any,
        compute_budget: int,
        ablation_flags: Dict[str, bool],
        task_key: Optional[str] = None,
        fallback_error: Optional[Exception] = None,
    ) -> BenchmarkRunResult:
        require_rust_functional("WolandBenchmarkAdapter._simulate_dialectic_bout")
