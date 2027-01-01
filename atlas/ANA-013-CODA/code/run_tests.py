"""Run each part's tests in its own process: python run_tests.py [part ...]

Parts keep their own modules with the same names (generate_figures, tests), so
one pytest process cannot collect them together. `shared/` is on the path for all.
"""

import os
import subprocess
import sys
from pathlib import Path

CODE = Path(__file__).resolve().parent
PARTS = ("base", "prim", "foc", "fda", "mur", "or_", "cs", "csq", "q", "a", "gtla")


def main(parts):
    env = dict(os.environ, PYTHONPATH=str(CODE / "shared"), PYTHONDONTWRITEBYTECODE="1")
    failed = []
    for part in parts or PARTS:
        cwd = CODE if part == "base" else CODE / part
        command = [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider"]
        done = subprocess.run(command + (["tests"] if part == "base" else ["."]), cwd=cwd,
                              env=env, capture_output=True, text=True, check=False)
        print(f"{part}: {done.stdout.strip().splitlines()[-1] if done.stdout.strip() else done.stderr}")
        if done.returncode:
            failed.append(part)
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
