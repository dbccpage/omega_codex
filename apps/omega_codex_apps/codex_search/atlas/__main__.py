"""Unified `python -m omega_engine_applications.omega_codex_apps.codex_search.atlas` CLI entry point."""

from __future__ import annotations

import argparse
import sys
from typing import Sequence

from .controllers import (
    run_build_dag_file_index,
    run_build_reconstruction_edition,
    run_build_reconstruction_map,
    run_build_wall_map,
    run_export_reconstruction,
    run_exporter_cli,
    run_memory_cli,
    run_package_wall_atlas,
    run_refresh_wall_atlas,
    run_verify_derivation_sources,
)

DISPATCH = {
    "memory": run_memory_cli,
    "export": run_exporter_cli,
    "edition": run_build_reconstruction_edition,
    "map": run_build_reconstruction_map,
    "file-index": run_build_dag_file_index,
    "export-reconstruction": run_export_reconstruction,
    "wall-map": run_build_wall_map,
    "package-wall": run_package_wall_atlas,
    "refresh-wall": run_refresh_wall_atlas,
    "verify-sources": run_verify_derivation_sources,
}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="python -m omega_engine_applications.omega_codex_apps.codex_search.atlas", description="Omega Codex Atlas unified CLI.")
    parser.add_argument("command", choices=sorted(DISPATCH), help="Atlas command to invoke")
    parser.add_argument("args", nargs=argparse.REMAINDER, help="Arguments forwarded to the subcommand")
    ns = parser.parse_args(list(argv) if argv is not None else None)
    return DISPATCH[ns.command](ns.args)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
