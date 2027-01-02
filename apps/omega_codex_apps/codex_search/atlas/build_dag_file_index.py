"""Build the offline DAG file index and its TSV from the Git edition used by the map."""
from __future__ import annotations

from pathlib import Path
import sys

_REPO_ROOT = str(Path(__file__).resolve().parents[4])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import run_build_dag_file_index


def main() -> None:
    raise SystemExit(run_build_dag_file_index(sys.argv[1:]))


if __name__ == "__main__":
    main()
