"""Run the MUB CLI from Omega or a detached collection, propagating its exit status."""
import os
from pathlib import Path
import sys


COLLECTION = Path(__file__).resolve().parents[2]
CANONICAL = COLLECTION.parent.parent / "code/rust/Cargo.toml"


def available_homes():
    return ("standalone", "canonical") if CANONICAL.is_file() else ("standalone",)


def command(home=None):
    requested = home or os.environ.get("MUB_RUST_HOME")
    if requested is None:
        requested = "canonical" if CANONICAL.is_file() else "standalone"
    if requested == "canonical":
        binary = os.environ.get("MUB_INVARIANT_SYSTEMS_BIN")
        manifest, package = CANONICAL, "omega_mub"
    elif requested == "standalone":
        binary = os.environ.get("MUB_STANDALONE_SYSTEMS_BIN")
        if home is None and not binary:
            binary = os.environ.get("MUB_INVARIANT_SYSTEMS_BIN")
        manifest, package = COLLECTION / "code/rust/Cargo.toml", "omega_mub_math"
    else:
        raise ValueError("MUB_RUST_HOME must be canonical or standalone")
    if binary:
        return [binary]
    return ["cargo", "run", "--quiet", "--locked", "--offline", "--manifest-path",
            str(manifest), "-p", package, "--bin", "mub_invariant_systems", "--"]


if __name__ == "__main__":
    try:
        args = command() + sys.argv[1:]
        os.execvp(args[0], args)
    except (OSError, ValueError) as error:
        sys.exit(str(error))
