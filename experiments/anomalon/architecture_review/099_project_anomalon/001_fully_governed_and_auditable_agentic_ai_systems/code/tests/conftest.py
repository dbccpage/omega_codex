"""conftest.py for Genesis 007 governed swarm tests."""

import sys
from pathlib import Path

code_dir = Path(__file__).resolve().parent.parent
for source_dir in (code_dir, code_dir / "tests" / "adversarial"):
    if str(source_dir) not in sys.path:
        sys.path.insert(0, str(source_dir))
