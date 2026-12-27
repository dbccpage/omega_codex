"""Repository path constants shared by the fm/code check scripts.

Single owner for the repository root and the Verifications directory, so a
directory rename is a one-line change here instead of a sweep through every
checker. Scripts in this directory run by path (`python3 fm/code/check_*.py`),
which puts this directory on `sys.path`, so a plain sibling import is the
correct mechanism — no package, no path surgery.
"""
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[2]
VERIFICATIONS = REPOSITORY / "fm" / "lean" / "Verifications"
