"""Run the two unchanged LGGR custody suites against their original path names."""
from pathlib import Path
import os
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parents[4]
    with tempfile.TemporaryDirectory() as folder:
        view = Path(folder)
        # Expose current bytes under the layout recorded in both manifests.
        aliases = {
            "dag": "dag",
            "lean4": "lean4",
            "operations": "operations",
            "code/rust/src": "code/rust/src",
            "code/rust/checks": "code/rust/src/checks",
            "atlas/archive/040_lggr": "atlas/archive/005_local_green_global_red_lggr",
            "atlas/archive/050_lggr_local_green_global_red": "atlas/archive/005_local_green_global_red_lggr",
        }
        for historical, current in aliases.items():
            link = view / historical
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(root / current, target_is_directory=True)
        subprocess.run(
            ["cargo", "test", "--offline", "--manifest-path", str(root / "code/rust/Cargo.toml"),
             "-p", "checks_g09", "--test", "test_lggr_packet_insufficiency", "--test", "test_lggr_zero_gate",
             "custody"],
            cwd=root, env={**os.environ, "OMEGA_CODEX_ROOT": str(view)}, check=True,
        )


if __name__ == "__main__":
    main()
