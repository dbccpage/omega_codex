"""Git through a subprocess (implements the ``GitRunner`` port)."""
from __future__ import annotations

import os
import subprocess


def subprocess_git(args, cwd):
    env = os.environ.copy()
    env["GIT_TERMINAL_PROMPT"] = "0"
    completed = subprocess.run(
        ["git", *args],
        cwd=cwd,
        check=False,
        capture_output=True,
        text=True,
        encoding="utf-8",
        env=env,
    )
    return completed.returncode, completed.stdout, completed.stderr
