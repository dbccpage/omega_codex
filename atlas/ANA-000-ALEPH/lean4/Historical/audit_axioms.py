#!/usr/bin/env python3
"""Print the axiom dependencies of every named theorem in MinusOneToToe."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import tempfile


THEOREM = re.compile(r"^(?:@\[[^\]]*\]\s+)?(?:(?:private|protected)\s+)?theorem\s+(\S+)")
SCOPE = re.compile(r"^(?:namespace|section)(?:\s|$)")
END = re.compile(r"^end(?:\s|$)")
AXIOMS = re.compile(r"^'(.*?)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                    re.MULTILINE)
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def instrument(source):
    """Emit each inspection before leaving the theorem's declaration scope."""
    code, scopes, count = [], [[]], 0
    for line in source.splitlines():
        if line.startswith("#print axioms "):
            continue
        if SCOPE.match(line):
            scopes.append([])
        elif END.match(line):
            code.extend(f"#print axioms {name}" for name in scopes.pop())
        elif theorem := THEOREM.match(line):
            scopes[-1].append(theorem[1])
            count += 1
        code.append(line)
    if len(scopes) != 1:
        raise ValueError("unclosed declaration scope")
    code.extend(f"#print axioms {name}" for name in scopes[0])
    return "\n".join(code) + "\n", count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="path to the pinned Lean executable")
    parser.add_argument("--source", type=Path, default=Path(__file__).with_name("MinusOneToToe.lean"))
    args = parser.parse_args()
    source, expected = instrument(args.source.read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        copy = Path(scratch) / "MinusOneToToeAudit.lean"
        copy.write_text(source, encoding="utf-8")
        result = subprocess.run([args.lean, "-DwarningAsError=true", str(copy)],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    if result.returncode:
        return result.returncode
    census = dict(AXIOMS.findall(result.stdout))
    if len(census) != expected:
        parser.error(f"expected {expected} named theorem receipts, found {len(census)}")
    sets = Counter(tuple(sorted(filter(None, map(str.strip, axioms.split(",")))))
                   for axioms in census.values())
    for axioms, count in sorted(sets.items()):
        print(f"{count} theorem(s): [{', '.join(axioms)}]")
    unexpected = set().union(*sets) - ALLOWED
    if unexpected:
        parser.error("unexpected axioms: " + ", ".join(sorted(unexpected)))
    print(f"Checked {expected} named theorems.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
