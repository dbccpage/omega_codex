"""Report the kernel axiom dependencies of the paper's built Lean modules."""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import tomllib


LEAN_QUERY = """import Lean
import {module}
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{module} | throwError "module missing"
  for (decl, info) in env.constants.toList do
    if info.isTheorem && env.getModuleIdxFor? decl == some idx then
      let axioms ← collectAxioms decl
      let deps := String.intercalate "," (axioms.toList.map toString)
      logInfo ("AXIOM-ROW " ++ toString decl ++ "|" ++ deps)
"""


def audit_module(folder: Path, module: str) -> dict[str, set[str]]:
    completed = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=folder, input=LEAN_QUERY.format(module=module),
        capture_output=True, text=True, encoding="utf-8",
    )
    if completed.returncode:
        raise RuntimeError(f"{module}\n{completed.stdout}{completed.stderr}")
    rows = {}
    for line in completed.stdout.splitlines():
        _, marker, payload = line.partition("AXIOM-ROW ")
        if marker:
            name, deps = payload.split("|", 1)
            rows[name] = set(filter(None, deps.split(",")))
    if not rows:
        raise ValueError(f"No theorem constants reported for {module}")
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="also list each theorem constant")
    args = parser.parse_args()
    lean = Path(__file__).resolve().parents[2] / "lean4"
    unexpected = set()
    for folder in (lean, lean / "mathlib"):
        with (folder / "lakefile.toml").open("rb") as handle:
            config = tomllib.load(handle)
        for library in config["lean_lib"]:
            for module in library["roots"]:
                rows = audit_module(folder, module)
                union = set().union(*rows.values())
                unexpected.update(union - {"propext", "Classical.choice", "Quot.sound"})
                print(f"{module}: {len(rows)} theorem constants; {', '.join(sorted(union)) or 'none'}")
                if args.details:
                    for name, deps in sorted(rows.items()):
                        print(f"  {name}: {', '.join(sorted(deps)) or 'none'}")
    if unexpected:
        raise SystemExit(f"Unexpected axiom dependencies: {', '.join(sorted(unexpected))}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
