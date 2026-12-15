"""Run the Omega Engine — Subobject Classifier (Ω).

DEPRECATED: This script is a backward-compatibility wrapper.
Use `python -m omega_py <command> [flags]` instead.

All logic has been moved to the omega_py clean architecture:
    omega_py/cli.py                   — command dispatch
    omega_py/config.py                — paths + omega_engine.yaml loader
    omega_py/application/             — use-case modules:
        crystallize.py, stamp.py, normalize.py, ingest.py, govern.py
    omega_py/bridge.py                — PyO3 FFI to Rust Tower
    omega_py/bridges/                 — typed FFI wrappers

Usage (new):
    python -m omega_py crystallize [--execute]
    python -m omega_py normalize [--dry-run]
    python -m omega_py ingest [--dry-run]
    python -m omega_py stamp [--execute]
    python -m omega_py govern [--json]
    python -m omega_py classify [--json]
    python -m omega_py perceive "prompt"
    python -m omega_py solve --file path.md
    python -m omega_py self-observe [--repair]
    python -m omega_py metrics [--json]
    python -m omega_py registry [--propose]
    python -m omega_py bezdomny

Usage (legacy — this file):
    python scripts/run_omega.py <command> [flags]
"""

import sys
from pathlib import Path

# Ensure project root is importable
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))


def main() -> None:
    from courage.cli import main as cli_main
    cli_main()


if __name__ == "__main__":
    main()
