"""Save or verify the Atlas page's own SVG and TSV downloads."""
from __future__ import annotations

from pathlib import Path
import sys

_REPO_ROOT = str(Path(__file__).resolve().parents[4])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import EXPORTS, run_export_reconstruction


def main() -> None:
    raise SystemExit(run_export_reconstruction(sys.argv[1:]))


if __name__ == "__main__":
    main()
