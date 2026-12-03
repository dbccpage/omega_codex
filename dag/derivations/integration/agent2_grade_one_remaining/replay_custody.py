"""Replay the LGGR custody suites against their recorded hashes in this checkout."""
import os
from pathlib import Path
import subprocess


def main():
    root = Path(__file__).resolve().parents[4]
    subprocess.run(
        ["cargo", "test", "--offline", "--manifest-path", str(root / "code/rust/Cargo.toml"),
         "-p", "checks_g09", "--test", "test_lggr_packet_insufficiency", "--test", "test_lggr_zero_gate",
         "custody"],
        cwd=root, env={**os.environ, "OMEGA_CODEX_ROOT": str(root)}, check=True,
    )


if __name__ == "__main__":
    main()
