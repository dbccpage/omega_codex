"""Run the nine source-bound native wire reader contracts locally."""

from __future__ import annotations

import argparse
import json
import subprocess
from pathlib import Path

from omega_engine_woland.infrastructure.wire_contracts import run_wire_pair_conformance


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = run_wire_pair_conformance(args.repository, output_dir=args.output_dir)
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        print(json.dumps({"status": "REFUSED", "reason": str(exc), "authority_effect": "None"}))
        return 1
    encoded = json.dumps(report, indent=2) + "\n"
    (args.output_dir / "wire-pair-report.json").write_text(encoded, encoding="utf-8")
    print(encoded)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
