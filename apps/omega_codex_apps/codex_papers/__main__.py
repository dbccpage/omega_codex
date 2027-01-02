"""Command-line entry point for Codex paper authoring."""

import sys

from .controllers.codex_cli import main

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    raise SystemExit(main())
