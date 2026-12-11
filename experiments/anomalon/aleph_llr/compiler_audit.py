"""Verify LLR imports, declaration owners, statements and transitive axiom sets.

Run after building the named targets in the root package. Use --baseline in a
cold checkout of the v2 tested commit to audit the original three modules.
"""

import argparse
import re
import subprocess
from pathlib import Path

from differential_check import ROOT, lean

READOUT = "0.8.1.0.4.LastLiteralReportReadout"
CANONICAL = "0.8.1.0.5.LastLiteralCanonical"


def lake_paths(*args):
    output = subprocess.check_output(["lake", "env", "lean", *args], cwd=ROOT, text=True)
    return [Path(line).resolve(strict=True) for line in output.splitlines()]


def compiler_sources(entries):
    toolchain, = lake_paths("--print-prefix")
    init = toolchain / "src/lean/Init.lean"
    project = ROOT / "fm/lean"
    todo = list(entries)
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        for dep in lake_paths("--src-deps", str(path)):
            if dep == init:
                continue
            if not dep.is_relative_to(project) or "Mathlib" in dep.parts:
                raise ValueError(f"Unexpected import from {path}: {dep}")
            todo.append(dep)
    return seen


def declarations(modules, entries):
    commands = ["import Lean", *(f"import Aleph.«{entry.stem}»" for entry in entries)]
    names = set()
    for module in sorted(modules):
        source = module.read_text()
        namespace = re.search(r"^namespace (\S+)", source, re.MULTILINE)[1]
        for decl in re.findall(r"^(?:def|theorem|structure|abbrev) (\S+)", source, re.MULTILINE):
            name = f"{namespace}.{decl}"
            names.add(name)
            commands.extend([
                f"#check @{name}", f"#print axioms {name}",
                f"run_cmd do\n  unless (← Lean.findModuleOf? ``{name}) == "
                f'some `Aleph.«{module.stem}» do throwError "Wrong owner for {name}"',
            ])
    result = lean("\n".join(commands))
    reported = set()
    for name, axioms in re.findall(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        result, re.MULTILINE,
    ):
        if axioms and set(axioms.split(", ")) - {"propext", "Quot.sound"}:
            raise ValueError(f"{name}: {axioms}")
        reported.add(name)
    if names != reported:
        raise ValueError(f"Axiom census mismatch: {names ^ reported}")
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    base = ROOT / "fm/lean/Aleph"
    entries = [base / f"{READOUT}.lean"]
    if not args.baseline:
        entries.append(base / f"{CANONICAL}.lean")
    closure = compiler_sources(entries)
    modules = [path for path in closure if "LastLiteral" in path.name]
    count = declarations(modules, entries)
    print(f"{len(closure)} project sources; toolchain boundary Init; "
          f"{count} declaration owners, types and axiom sets checked")


if __name__ == "__main__":
    main()
