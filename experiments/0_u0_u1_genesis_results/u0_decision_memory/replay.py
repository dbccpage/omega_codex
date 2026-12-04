"""Run the U0 decision-memory study from the Genesis results collection."""
from pathlib import Path
from runpy import run_path


if __name__ == "__main__":
    archive = Path(__file__).resolve().parents[3] / "atlas" / "archive" / "000_genesis"
    run_path(str(archive / "000_u0_eschaton" / "decision_memory" / "replay.py"), run_name="__main__")
