"""Run the byte-pinned review driver on its original input layout."""
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from replay_layout import replay
    replay(Path(__file__).resolve())
