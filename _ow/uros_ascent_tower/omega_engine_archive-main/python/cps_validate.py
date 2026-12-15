"""
--- yaml
title: cps_validate
file_name: cps_validate.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/observability/cps_validate.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Stand-alone CPS schema validator. Use from CI or scripts to validate one or more CPS files.
"""

from __future__ import annotations

import argparse
import glob
import os
import sys

from anomalon_kernel.infrastructure.observability.cps_collector import _validate_schema


def main() -> int:
    ap = argparse.ArgumentParser(description="Validate CPS file(s) against JSON schema")
    ap.add_argument(
        "--schema",
        required=True,
        help="Path to CPS JSON schema",
    )
    ap.add_argument(
        "--cps",
        nargs="+",
        default=[".artifacts/call_path/*.cps.json"],
        help="Glob(s) for CPS files to validate",
    )
    args = ap.parse_args()
    files: list[str] = []
    for g in args.cps:
        files.extend(glob.glob(g))
    if not files:
        sys.stderr.write("No CPS files to validate\n")
        return 1
    bad: list[tuple[str, str]] = []
    for f in files:
        ok, err = _validate_schema(f, args.schema)
        if not ok:
            bad.append((f, err or "unknown"))
    if bad:
        sys.stderr.write("CPS schema validation failed:\n")
        for path, err in bad:
            sys.stderr.write(f"  - {path}: {err}\n")
        return 2
    print(f"Validated {len(files)} CPS file(s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
