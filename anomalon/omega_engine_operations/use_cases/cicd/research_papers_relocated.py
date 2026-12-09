"""Advisory stand-in for paper checks that now live in Omega Codex.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys

MESSAGE = (
    "Research papers live at atlas/papers in this checkout. "
    "This advisory entry exits 0 so the Anomalon gate id stays in the catalog."
)


def main(argv: list[str] | None = None) -> int:
    del argv
    print(MESSAGE)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
