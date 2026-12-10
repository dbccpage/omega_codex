# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from omega_engine_majorana.adapters.graph_to_complex import GraphToComplexAdapter
from omega_engine_majorana.engines.terminalizer import terminalize


def resolve_trace_residual(
    shots: list[int],
    num_checks: int,
    shot_checks: list[int] | None = None,
    readout_policy: str = "majority",
    threshold: float = 0.5,
    declared_window: list[int] | None = None,
) -> list[int]:
    """Resolve a raw sequence of shots into a binary residual vector of size num_checks."""
    if type(num_checks) is not int or num_checks < 1:
        raise ValueError("A trace requires at least one check")
    if not shots or any(type(bit) is not int or bit not in (0, 1) for bit in shots):
        raise ValueError("Supply observed binary shots")
    if readout_policy not in ("majority", "threshold", "declared_window"):
        raise ValueError("Unknown readout policy")
    if readout_policy == "threshold" and (type(threshold) not in (int, float) or not 0 <= threshold <= 1):
        raise ValueError("Threshold must be a number between 0 and 1")
    if readout_policy == "declared_window" and declared_window is None:
        raise ValueError("Missing declared window")
    if declared_window is not None and (
        len(declared_window) != 2 or any(type(i) is not int for i in declared_window)
        or not 0 <= declared_window[0] < declared_window[1]
    ):
        raise ValueError("A window needs integer bounds 0 <= start < end")

    groups: list[list[int]] = [[] for _ in range(num_checks)]
    if shot_checks is None:
        block, remainder = divmod(len(shots), num_checks)
        for index, bit in enumerate(shots):
            target = index % num_checks if remainder else index // block
            groups[target].append(bit)
    else:
        for target, bit in zip(shot_checks, shots, strict=True):
            if type(target) is not int or not 0 <= target < num_checks:
                raise ValueError("Shot references an unknown check")
            groups[target].append(bit)

    residual = []
    for index, group in enumerate(groups):
        if declared_window is not None:
            start, end = declared_window
            if end > len(group):
                raise ValueError(f"Check {index} lacks the requested observation window")
            group = group[start:end]
        if not group:
            raise ValueError(f"No observations for check {index}")
        if readout_policy == "threshold":
            residual.append(int(sum(group) / len(group) >= threshold))
        else:
            residual.append(int(2 * sum(group) > len(group)))
    return residual


def _invalid_trace(reason: str, code: str) -> dict[str, Any]:
    return {
        "terminal_status": "RepresentationInvalid",
        "reason": reason,
        "certificate_alpha": None,
        "normal_form": None,
        "coherence_witness": None,
        "q1_norm": None,
        "algebraic_class_id": f"representation-invalid:{code}",
    }


def process_trace(trace_data: dict[str, Any]) -> dict[str, Any]:
    """Resolve the declared readings and classify their residual on the supplied graph."""
    if not isinstance(trace_data, dict):
        return _invalid_trace("Expected a trace object", "malformed_trace")
    checks = trace_data.get("declared_parity_checks")
    if not checks:
        return _invalid_trace("Missing declared_parity_checks", "missing_checks")
    if not isinstance(checks, (list, tuple)) or any(
        not isinstance(edge, (list, tuple)) or len(edge) != 2 for edge in checks
    ):
        return _invalid_trace("Each declared check must be an edge pair of length 2", "malformed_checks")
    try:
        vertices = sorted({v for edge in checks for v in edge})
        indices = {v: i for i, v in enumerate(vertices)}
        edges = [(indices[u], indices[v]) for u, v in checks]
        faces = trace_data.get("declared_cycles", [])
        adapter = GraphToComplexAdapter(vertices, edges, [] if faces is None else faces)
    except (TypeError, ValueError) as exc:
        return _invalid_trace(str(exc), "complex_reconstruction_error")

    try:
        residual = resolve_trace_residual(
            trace_data.get("shots", []), len(checks), trace_data.get("shot_checks"),
            trace_data.get("readout_policy", "majority"), trace_data.get("threshold", 0.5),
            trace_data.get("declared_window"),
        )
    except (TypeError, ValueError) as exc:
        return _invalid_trace(str(exc), "invalid_observations")
    return terminalize(adapter.D0, adapter.D1, residual)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Ingest raw parity traces and resolve obstruction classes"
    )
    parser.add_argument("trace_file", type=Path, help="Path to raw trace JSON file")
    args = parser.parse_args()

    try:
        with args.trace_file.open("r", encoding="utf-8") as f:
            trace_data = json.load(f)

        result = process_trace(trace_data)
        print(json.dumps(result, indent=2))
        return int(result["terminal_status"] == "RepresentationInvalid")
    except (OSError, ValueError) as e:
        print(json.dumps({"error": f"Trace processing failed: {str(e)}"}, indent=2))
        return 1


if __name__ == "__main__":
    sys.exit(main())
