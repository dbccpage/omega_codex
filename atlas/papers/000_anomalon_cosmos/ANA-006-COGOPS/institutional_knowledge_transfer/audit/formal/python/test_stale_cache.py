"""Compile two editions with the same theorem name and axiom set, then check the imported type."""
import argparse
import os
from pathlib import Path
import shutil
import tempfile
from unittest.mock import patch

from replay import build_library, cmd, demand, parse_axioms, pinned_lean, preflight


def run(lean, temporary):
    mirror = temporary / "mirror"
    cache = mirror / ".lake/build/lib/lean"
    cache.mkdir(parents=True)
    source = mirror / "lean4"
    source.mkdir()
    claim = source / "Claim.lean"
    value = source / "Value.lean"
    old_env = {**os.environ, "LEAN_PATH": str(cache)}

    def edition(n):
        value.write_text(f"def fixtureValue : Nat := {n}\n", encoding="utf-8")
        claim.write_text(f"import Value\ntheorem fixtureClaim : fixtureValue = {n} := rfl\n", encoding="utf-8")

    def probe(n, env):
        text = f"import Claim\nexample : fixtureValue = {n} := fixtureClaim\n#print axioms fixtureClaim\n"
        demand(parse_axioms(cmd([lean, "--stdin"], env, text)) == {"fixtureClaim": []}, "fixture axiom list")

    edition(0)
    for name in ("Value", "Claim"):
        cmd([lean, "-R", ".", "-o", cache / (name + ".olean"), name + ".lean"], old_env, cwd=source)
    edition(1)
    probe(0, old_env)  # The cached theorem still has the previous type.
    fresh = temporary / "fresh"
    fresh.mkdir()
    with patch.dict(os.environ, {"LEAN_PATH": str(cache)}):
        env, artifacts = build_library(lean, fresh, ["lean4/Claim.lean"], lambda p: (mirror / p).read_bytes(), mirror, mirror)
    demand(set(artifacts) == {"lean4/Claim.lean", "lean4/Value.lean"}, "missing fixture dependency")
    probe(1, env)
    print("PASS stale module and dependency excluded. The imported fixtureClaim has the restored source type.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=shutil.which("lean"), required=not shutil.which("lean"))
    args = parser.parse_args()
    preflight()
    with tempfile.TemporaryDirectory(prefix="institution-stale-") as work:
        compiler, _ = pinned_lean(args.lean)
        run(compiler, Path(work))
