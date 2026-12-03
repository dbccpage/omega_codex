"""Run the repository's MUB command with the same arguments, JSON and exit status."""
import os
from pathlib import Path
import sys


def main():
    binary = os.environ.get("MUB_INVARIANT_SYSTEMS_BIN")
    manifest = Path(__file__).resolve().parents[4] / "code/rust/Cargo.toml"
    command = [binary] if binary else [
        "cargo", "run", "--quiet", "--locked", "--offline",
        "--manifest-path", str(manifest), "-p", "omega_mub",
        "--bin", "mub_invariant_systems", "--",
    ]
    try:
        os.execvp(command[0], [*command, *sys.argv[1:]])
    except OSError as error:
        sys.exit(f"Could not start {command[0]}: {error}")


if __name__ == "__main__":
    main()
