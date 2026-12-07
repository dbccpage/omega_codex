"""Put this folder on sys.path so test_smplrepo.py can import its sibling smplrepo."""
from pathlib import Path
import sys

_SCRIPT_DIRECTORY = str(Path(__file__).resolve().parent)
if _SCRIPT_DIRECTORY not in sys.path:
    sys.path.insert(0, _SCRIPT_DIRECTORY)
