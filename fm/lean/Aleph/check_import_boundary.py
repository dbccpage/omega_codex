"""Check the local import closure of every tracked Aleph source."""

import re
import subprocess
import tomllib
from collections import deque
from functools import cache
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
FM = Path("fm/lean")
FORBIDDEN = {
    "AlephExternal", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
    "Plausible", "LeanSearchClient", "ImportGraph",
}


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args]).decode()


@cache
def local_imports(path):
    """Read the import header, respecting nested block comments."""
    full_path = ROOT / path
    if full_path.is_file():
        stream = full_path.open(encoding="utf-8")
    else:
        stream = StringIO(git("show", f":{path.as_posix()}"))
    depth = 0
    names = []
    with stream:
        for line in stream:
            code = []
            for token in re.split(r"(/-|-\/|--)", line):
                if token == "/-":
                    depth += 1
                elif token == "-/" and depth:
                    depth -= 1
                elif token == "--" and not depth:
                    break
                elif not depth:
                    code.append(token)
            line = "".join(code).strip().lstrip("\ufeff")
            if line in {"", "module", "prelude"}:
                continue
            match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)", line)
            if not match:
                break
            names.extend(match[1].split())
    return names


def main():
    files = {Path(path) for path in git("ls-files", "-z", "--", "*.lean").split("\0") if path}
    roots = {FM / "AnomalonCosmos", FM / "Math", FM / "ProofChecks"}
    for config in (FM / "lakefile.toml", Path("lakefile.toml")):
        for library in tomllib.loads((ROOT / config).read_text()).get("lean_lib", []):
            roots.add((ROOT / config.parent / library.get("srcDir", ".")).resolve().relative_to(ROOT))

    @cache
    def sources(name):
        parts = [quoted or plain for quoted, plain in re.findall(r"«([^»]+)»|([^.]+)", name)]
        suffix = Path(*parts[:-1], parts[-1] + ".lean")
        return {root / suffix for root in roots} & files

    external_math = FM / "Aleph" / "AlephExternal"
    seeds = {
        p for p in files
        if p == FM / "Aleph.lean"
        or (p.is_relative_to(FM / "Aleph") and not p.is_relative_to(external_math))
    }
    visited = set(seeds)
    pending = deque(sorted(seeds))
    missing = set()
    violations = set()
    while pending:
        path = pending.popleft()
        for name in local_imports(path):
            namespace = name.split(".", 1)[0]
            if namespace in FORBIDDEN:
                violations.add((path, name))
                continue
            resolved = sources(name)
            if not resolved and namespace not in {"Init", "Lean", "Std"}:
                missing.add(name)
                if namespace == "Aleph":
                    violations.add((path, f"missing {name}"))
            for source in sorted(resolved - visited):
                visited.add(source)
                pending.append(source)

    for path, name in sorted(violations):
        print(f"{path}: {name}")
    print(f"Checked {len(seeds)} Aleph sources and {len(visited) - len(seeds)} local dependencies.")
    if missing:
        print(f"{len(missing)} unavailable imports outside the checked local graph: " + ", ".join(sorted(missing)))
    return bool(violations)


if __name__ == "__main__":
    raise SystemExit(main())
