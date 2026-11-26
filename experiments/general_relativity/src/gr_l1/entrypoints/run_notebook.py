"""TPP Launcher & Automated Notebook Execution Script for Paper Package 002.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path


def main(notebook_path: Path | None = None) -> int:
    """Execute reviewer notebook code cells in order."""
    if notebook_path is None:
        exp_root = Path(__file__).resolve().parents[3]
        notebook_path = (
            exp_root / "jupyter_notebooks" / "reviewer_constraint_closure_l1.ipynb"
        )

    if not notebook_path.exists():
        print(f"ERROR: Notebook path {notebook_path} does not exist!")
        return 1

    nb_data = json.loads(notebook_path.read_text(encoding="utf-8"))
    global_env: dict[str, object] = {}
    for code_cell_count, cell in enumerate(
        (c for c in nb_data.get("cells", ()) if c.get("cell_type") == "code"),
        start=1,
    ):
        code_str = "".join(cell.get("source", ()))
        try:
            exec(compile(code_str, f"<cell-{code_cell_count}>", "exec"), global_env)
        except Exception as exc:
            print(f"ERROR executing Cell {code_cell_count}: {exc}")
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

__all__ = ["main"]
