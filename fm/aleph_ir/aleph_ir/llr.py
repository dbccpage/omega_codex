"""Access the independent last-literal report oracle. AuthorityEffect: None."""
from pathlib import Path

from llr import reference_sweep as _oracle

LLR_DIR = Path(__file__).resolve().parent.parent / "llr"


def reference_sweep():
    """Return the same oracle module used by the standalone LLR audits."""
    return _oracle
