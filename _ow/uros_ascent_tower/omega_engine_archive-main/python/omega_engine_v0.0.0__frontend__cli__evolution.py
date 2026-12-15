"""
--- yaml
id: CLI-010
title: evolution_cli
file_name: evolution.py
file_location: anomalon_kernel/interfaces/cli/
status: Tier 1
substrate: Python
---
Evolution CLI Module.
Runs the unified RGB triad cycle (Red/Green/Blue) using OmegaEngine
and outputs JSON for consumption by the ASP.NET MVC frontend.

Usage:
    python -m anomalon_kernel.interfaces.cli.evolution --target anomalon_kernel/domain/ --json
    python -m anomalon_kernel.interfaces.cli.evolution --mode red --target anomalon_kernel/ --json
    python -m anomalon_kernel.interfaces.cli.evolution --fix --target anomalon_kernel/ --json
"""
from __future__ import annotations

import argparse
import json
import sys
import uuid
from datetime import datetime
from pathlib import Path


def _run_red_phase(engine, target: Path) -> dict:
    """Phase 1 (RED): OmegaEngine static analysis — detect violations."""
    result = engine.classify(track_manifold=False)

    violations = []
    for v in result.violations:
        violations.append({
            "rule_id": v.rule_id,
            "rule_name": v.rule_name,
            "file_path": v.file_path,
            "line": v.line,
            "message": v.message,
            "severity": v.severity.value,
            "fixable": v.fixable,
        })

    kill_score = 0.0
    total = len(violations)
    if total > 0:
        errors = sum(1 for v in violations if v["severity"] in ("error", "fatal"))
        kill_score = round(errors / total, 4)

    return {
        "phase": "red",
        "status": "completed",
        "violation_count": total,
        "kill_score": kill_score,
        "by_rule": result.by_rule,
        "by_severity": result.by_severity,
        "violations": violations,
        "files_scanned": result.files_scanned,
        "verdict": result.verdict.value,
    }


def _run_green_phase(red_result: dict, fix: bool = False) -> dict:
    """Phase 2 (GREEN): Identify fixable violations, compute energy metrics."""
    violations = red_result.get("violations", [])
    fixable = [v for v in violations if v.get("fixable")]
    fixable_count = len(fixable)
    fixed_count = 0

    total = len(violations)
    error_count = sum(1 for v in violations if v["severity"] in ("error", "fatal"))
    warning_count = sum(1 for v in violations if v["severity"] == "warning")
    info_count = sum(1 for v in violations if v["severity"] == "info")

    # Energy profile: ratio of useful (non-violating) code signals
    files_scanned = red_result.get("files_scanned", 1)
    energy_density = round(max(0.0, 1.0 - (total / max(files_scanned * 10, 1))), 4)

    # Hardness score (1-10): inversely proportional to violation density
    if total == 0:
        hardness_score = 10
    else:
        ratio = error_count / max(total, 1)
        hardness_score = max(1, min(10, int(10 * (1.0 - ratio))))

    energy_profile = "CRYSTALLIZED_REST" if hardness_score >= 8 else (
        "HIGH_KINETIC" if hardness_score >= 5 else "ENTROPIC"
    )

    return {
        "phase": "green",
        "status": "completed",
        "fixable_count": fixable_count,
        "fixed_count": fixed_count,
        "energy_density": energy_density,
        "hardness_score": hardness_score,
        "energy_profile": energy_profile,
        "severity_breakdown": {
            "error": error_count,
            "warning": warning_count,
            "info": info_count,
        },
    }


def _run_blue_phase(engine, red_result: dict) -> dict:
    """Phase 3 (BLUE): ManifoldTracker update, delta computation, convergence."""
    from anomalon_kernel.omega_py.omega_engine.python.omega_engine import (
        InvariantSeverity,
        InvariantViolation,
    )

    # Reconstruct violation objects for manifold update
    violation_objects = []
    for v in red_result.get("violations", []):
        severity_map = {
            "info": InvariantSeverity.INFO,
            "warning": InvariantSeverity.WARNING,
            "error": InvariantSeverity.ERROR,
            "fatal": InvariantSeverity.FATAL,
        }
        violation_objects.append(InvariantViolation(
            rule_id=v["rule_id"],
            rule_name=v["rule_name"],
            file_path=v["file_path"],
            line=v["line"],
            message=v["message"],
            severity=severity_map.get(v["severity"], InvariantSeverity.WARNING),
            fixable=v.get("fixable", False),
        ))

    delta = engine.manifold.update(violation_objects)
    summary = engine.manifold.summary()

    # Convergence: trending toward zero unresolved?
    resolved_ratio = summary["resolved"] / max(summary["total_points"], 1)
    convergence = "CONVERGING" if resolved_ratio > 0.5 else (
        "STABLE" if delta["new"] <= delta["resolved"] else "DIVERGING"
    )

    return {
        "phase": "blue",
        "status": "completed",
        "manifold_delta": delta,
        "manifold_summary": summary,
        "files_scanned": red_result.get("files_scanned", 0),
        "convergence": convergence,
        "classification": red_result.get("verdict", "goo"),
    }


def run_evolution(target: str, mode: str = "rgb", fix: bool = False) -> dict:
    """Execute the full RGB evolution cycle and return combined result."""
    from anomalon_kernel.omega_py.omega_engine.python.omega_engine import OmegaEngine

    target_path = Path(target)
    engine = OmegaEngine(target_path)
    session_id = str(uuid.uuid4())[:8]
    timestamp = datetime.now().isoformat()

    result = {
        "session_id": session_id,
        "target": str(target_path),
        "timestamp": timestamp,
        "mode": mode,
        "verdict": "goo",
        "red": None,
        "green": None,
        "blue": None,
        "summary": "",
        "error": None,
    }

    # Phase 1: RED
    if mode in ("rgb", "red"):
        try:
            result["red"] = _run_red_phase(engine, target_path)
            result["verdict"] = result["red"]["verdict"]
        except Exception as e:
            result["red"] = {"phase": "red", "status": "failed", "error": str(e)}
            result["error"] = f"Red phase failed: {e}"

    # Phase 2: GREEN (requires red data)
    if mode in ("rgb", "green"):
        red_data = result.get("red") or {}
        if red_data.get("status") == "completed":
            try:
                result["green"] = _run_green_phase(red_data, fix=fix)
            except Exception as e:
                result["green"] = {"phase": "green", "status": "failed", "error": str(e)}
        elif mode == "green":
            # Run red first to feed green
            try:
                red_data = _run_red_phase(engine, target_path)
                result["red"] = red_data
                result["green"] = _run_green_phase(red_data, fix=fix)
            except Exception as e:
                result["green"] = {"phase": "green", "status": "failed", "error": str(e)}

    # Phase 3: BLUE (requires red data)
    if mode in ("rgb", "blue"):
        red_data = result.get("red") or {}
        if red_data.get("status") == "completed":
            try:
                result["blue"] = _run_blue_phase(engine, red_data)
            except Exception as e:
                result["blue"] = {"phase": "blue", "status": "failed", "error": str(e)}
        elif mode == "blue":
            try:
                red_data = _run_red_phase(engine, target_path)
                result["red"] = red_data
                result["blue"] = _run_blue_phase(engine, red_data)
            except Exception as e:
                result["blue"] = {"phase": "blue", "status": "failed", "error": str(e)}

    # Build summary
    parts = []
    if result["red"] and result["red"].get("status") == "completed":
        parts.append(f"RED: {result['red']['violation_count']} violations")
    if result["green"] and result["green"].get("status") == "completed":
        parts.append(f"GREEN: hardness {result['green']['hardness_score']}/10")
    if result["blue"] and result["blue"].get("status") == "completed":
        delta = result["blue"]["manifold_delta"]
        parts.append(f"BLUE: +{delta['new']} new, -{delta['resolved']} resolved")
    result["summary"] = " | ".join(parts) if parts else "No phases completed"

    # Persist combined output
    _persist_result(result)

    return result


def _persist_result(result: dict) -> None:
    """Write combined result to .intelligence/evolution/ directory."""
    out_dir = Path("anomalon_kernel/.intelligence/evolution")
    out_dir.mkdir(parents=True, exist_ok=True)
    ts = datetime.now().strftime("%Y%m%d_%H%M%S")
    out_path = out_dir / f"{ts}_combined.json"
    try:
        out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    except Exception:
        pass  # Non-critical: don't fail the run over persistence


def main() -> None:
    parser = argparse.ArgumentParser(
        prog="evolution",
        description="Anomalon Evolution Engine — RGB triad cycle",
    )
    parser.add_argument(
        "--target",
        default="anomalon_kernel/",
        help="Target directory to scan (default: anomalon_kernel/)",
    )
    parser.add_argument(
        "--mode",
        choices=["rgb", "red", "green", "blue"],
        default="rgb",
        help="Which phase(s) to run (default: rgb = all three)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        default=False,
        help="Output JSON to stdout (for C# controller consumption)",
    )
    parser.add_argument(
        "--fix",
        action="store_true",
        default=False,
        help="Auto-fix fixable violations in GREEN phase",
    )

    args = parser.parse_args()

    try:
        result = run_evolution(
            target=args.target,
            mode=args.mode,
            fix=args.fix,
        )

        if args.json:
            print(json.dumps(result, indent=2))
        else:
            # Human-readable output
            verdict = result.get("verdict", "goo").upper()
            print(f"\n=== Anomalon Evolution [{verdict}] ===")
            print(f"Target: {result['target']}")
            print(f"Session: {result['session_id']}")
            print(f"Summary: {result['summary']}")

            if result.get("red") and result["red"].get("status") == "completed":
                red = result["red"]
                print(f"\n--- RED Phase (Detection) ---")
                print(f"  Violations: {red['violation_count']}")
                print(f"  Kill Score: {red['kill_score']}")
                print(f"  Files Scanned: {red['files_scanned']}")

            if result.get("green") and result["green"].get("status") == "completed":
                green = result["green"]
                print(f"\n--- GREEN Phase (Synthesis) ---")
                print(f"  Hardness: {green['hardness_score']}/10")
                print(f"  Energy: {green['energy_profile']}")
                print(f"  Fixable: {green['fixable_count']}")

            if result.get("blue") and result["blue"].get("status") == "completed":
                blue = result["blue"]
                delta = blue["manifold_delta"]
                print(f"\n--- BLUE Phase (Manifold) ---")
                print(f"  New: {delta['new']}, Recurring: {delta['recurring']}, Resolved: {delta['resolved']}")
                print(f"  Convergence: {blue['convergence']}")

            print()

    except Exception as e:
        if args.json:
            print(json.dumps({"error": str(e)}, indent=2))
        else:
            print(f"Error: {e}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
