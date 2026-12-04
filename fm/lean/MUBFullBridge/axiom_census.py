"""Print and check the proof dependencies of the compiled bridge modules."""

from pathlib import Path
import subprocess
import tempfile


PACKAGE = Path(__file__).resolve().parent
SOURCES = PACKAGE / "MUBFullBridge"

# The Lean environment records the defining module, even for a theorem declared
# outside that module's namespace. Discover theorems from their compiled entries.
CENSUS = r"""
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (name, info) in env.constants do
    let some index := env.getModuleIdxFor? name | continue
    unless (`MUBFullBridge).isPrefixOf (env.header.moduleNames[index]!) do continue
    if info.isAxiom || info.isUnsafe then
      throwError "unverified declaration in bridge module: {name}"
    if info.isTheorem && !isPrivateName name then
      names := names.push name
  if names.isEmpty then throwError "no public bridge theorems found"
  for name in names.qsort Name.lt do
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "{name} depends on {dep}"
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Verified {names.size} public bridge theorems."
"""


def main():
    modules = [
        ".".join(path.relative_to(PACKAGE).with_suffix("").parts)
        for path in sorted(SOURCES.rglob("*.lean"))
    ]
    if not modules:
        raise SystemExit(f"No Lean modules in {SOURCES}")
    imports = "".join(f"import {module}\n" for module in ["Lean", *modules])
    with tempfile.TemporaryDirectory() as directory:
        driver = Path(directory) / "Census.lean"
        driver.write_text(imports + CENSUS, encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(driver)], cwd=PACKAGE, check=True)


if __name__ == "__main__":
    main()
