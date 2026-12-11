#!/usr/bin/env python3
"""Consolidated pipeline attestation and probe defect firewall linter.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from pathlib import Path


def get_repo_root() -> Path:
    for p in [Path.cwd(), *Path.cwd().parents]:
        if (p / ".git").exists() and (p / ".agents").exists():
            return p
    return Path(__file__).resolve().parents[4]


def check_pipeline_attestation(root: Path) -> int:
    errors = 0
    print("Checking pipeline attestation and probe firewall invariants...")

    # 1. Check for float tolerance violations in core guard implementations
    quotient_core = (
        root
        / "omega_engine_atlas"
        / "013_trace_zero_quotient_duality"
        / "code"
        / "trace_zero_quotient_duality_core.py"
    )
    if not quotient_core.is_file():
        print(f"[ERROR] Required core quotient duality solver missing: {quotient_core}")
        errors += 1
    else:
        content = quotient_core.read_text(encoding="utf-8")
        if "tol: float" in content or "tolerance: float" in content:
            print(
                "[ERROR] trace_zero_quotient_duality_core.py: Found float tolerance in exact quotient guard interface"
            )
            errors += 1
        if "Fraction" not in content:
            print(
                "[ERROR] trace_zero_quotient_duality_core.py: Missing exact rational Fraction usage in core solver"
            )
            errors += 1

    # 2. Check for probe defect firewall tests
    duality_test = (
        root
        / "omega_engine_atlas"
        / "013_trace_zero_quotient_duality"
        / "code"
        / "tests"
        / "test_trace_zero_quotient_duality.py"
    )
    if not duality_test.is_file():
        print(f"[ERROR] Required probe defect firewall test missing: {duality_test}")
        errors += 1
    else:
        content = duality_test.read_text(encoding="utf-8")
        if "STUCK" in content and "raise" not in content:
            print(f"[WARN] {duality_test.name}: Ensure STUCK does not launder probe errors")

    if errors == 0:
        print("[OK] Pipeline attestation invariants hold.")
        return 0
    else:
        print(f"[FAIL] Found {errors} attestation violations.")
        return 1


def main() -> int:
    if "--help" in sys.argv[1:] or "-h" in sys.argv[1:]:
        print(__doc__ or "Usage: check_pipeline_attestation.py")
        return 0
    return check_pipeline_attestation(get_repo_root())


if __name__ == "__main__":
    sys.exit(main())
