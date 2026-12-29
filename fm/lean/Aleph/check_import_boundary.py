"""Check Aleph's source import closure, numbered topology and theorem census."""

import argparse
import re
import subprocess
import tomllib
from collections import defaultdict, deque
from functools import cache
from pathlib import Path

from build_aleph_tree import (
    CORE_ROOTS,
    FORBIDDEN,
    RUNG,
    header_imports,
    lean_code,
    module_components,
)

ROOT = Path(__file__).resolve().parents[3]
FM = ROOT / "fm/lean"
ALEPH = FM / "Aleph"
ADDRESS = re.compile(r"^((?:[01]\.)\d+\.\d+\.\d+\.\d+)\.([^.]+)\.lean$")
THEOREM = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected|public)\s+)?"
                     r"(?:theorem|lemma)\s+([^\s({\[:]+)")
COMMAND = re.compile(r"(?m)^\s*(namespace\s+[^\s]+|section(?:[ \t]+[^\s]+)?|end(?:[ \t]+[^\s]+)?)\s*$")
AXIOMS = re.compile(r"(?m)^\s*#print[ \t]+axioms[ \t]+([^\s]+)")


def numbered(path: Path) -> tuple[tuple[int, ...], str] | None:
    if path.parent != ALEPH:
        return None
    match = ADDRESS.fullmatch(path.name)
    if match is None:
        return None
    return tuple(map(int, match[1].split("."))), match[2]


def rung(address: tuple[int, ...]) -> int:
    return int(RUNG[str(address[1])][1:])


def source_files() -> set[Path]:
    paths = subprocess.check_output(
        ["git", "-C", ROOT, "ls-files", "-c", "-o", "--exclude-standard", "-z", "--", "*.lean"]
    ).decode()
    return {ROOT / name for name in paths.split("\0") if name and (ROOT / name).is_file()}


def source_roots() -> set[Path]:
    roots = {FM / "AnomalonCosmos", FM / "Math", FM / "ProofChecks"}
    for config in (FM / "lakefile.toml", ROOT / "lakefile.toml"):
        data = tomllib.loads(config.read_text(encoding="utf-8"))
        for library in data.get("lean_lib", []) + data.get("lean_exe", []):
            roots.add((config.parent / library.get("srcDir", ".")).resolve())
    return roots


def theorem_census(code: str) -> tuple[set[str], set[str]]:
    """Resolve theorem declarations and census commands within namespaces."""
    events = [(m.start(), "scope", m) for m in COMMAND.finditer(code)]
    events += [(m.start(), "theorem", m) for m in THEOREM.finditer(code)]
    events += [(m.start(), "axiom", m) for m in AXIOMS.finditer(code)]
    stack: list[str] = []
    theorems: set[str] = set()
    commands = []
    for _, kind, match in sorted(events):
        if kind == "scope":
            verb, *parts = match[1].split()
            if verb == "end":
                if stack:
                    stack.pop()
            else:
                stack.append(parts[0] if verb == "namespace" else "")
            continue
        prefix = ".".join(filter(None, stack))
        if kind == "theorem":
            if match[1] != "private":
                theorems.add(".".join(filter(None, (prefix, match[2]))))
        else:
            commands.append((prefix, match[1]))

    checked = set()
    for prefix, declaration in commands:
        if declaration.startswith("_root_."):
            checked.add(declaration.removeprefix("_root_."))
            continue
        scope = prefix.split(".") if prefix else []
        for i in range(len(scope), -1, -1):
            candidate = ".".join([*scope[:i], declaration])
            if candidate in theorems:
                checked.add(candidate)
                break
    return theorems, checked


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--opening", action="store_true",
                     help="Limit numbered rules to R0 and the opening of R1")
    args = cli.parse_args()
    files = source_files()
    roots = source_roots()

    @cache
    def sources(name: str) -> set[Path]:
        parts = module_components(name)
        suffix = Path(*parts[:-1], parts[-1] + ".lean")
        return {root / suffix for root in roots} & files

    seeds = {
        p for p in files if p == FM / "Aleph.lean"
        or (p.is_relative_to(ALEPH) and not p.is_relative_to(ALEPH / "AlephExternal"))
    }
    numbered_sources = {p: spec for p in seeds if (spec := numbered(p)) is not None}
    selected = {
        p for p, (address, _) in numbered_sources.items()
        if not args.opening or (address[0] == 0 and
                                (address[1] == 0 or address[1:4] in
                                 {(1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2),
                                  (1, 1, 3), (1, 2, 0), (1, 3, 0), (1, 3, 1),
                                  (1, 3, 2), (1, 3, 3)}))
    }
    violations = set()
    missing = set()

    stems = defaultdict(list)
    addresses = defaultdict(list)
    for path, (address, stem) in numbered_sources.items():
        stems[stem].append(path)
        addresses[address].append(path)
    for index, label in ((stems, "duplicate stem"), (addresses, "duplicate address")):
        for key, paths in index.items():
            if len(paths) > 1 and selected.intersection(paths):
                for path in paths:
                    violations.add((path, f"{label} {key}"))

    for path in selected:
        source = path.read_text(encoding="utf-8")
        code = lean_code(source)
        if not re.search(r"(?m)^\s*set_option\s+autoImplicit\s+false\s*$", code):
            violations.add((path, "missing set_option autoImplicit false"))
        if "AuthorityEffect:" not in source:
            violations.add((path, "missing AuthorityEffect header"))
        declarations, checked = theorem_census(code)
        for theorem in declarations - checked:
            violations.add((path, f"missing #print axioms {theorem}"))
        nonliterals = re.sub(r'"(?:\\.|[^"\\])*"|«[^»]*»', "", code)
        for match in re.finditer(r"(?m)^\s*(?:private\s+)?axiom\s+\w+|\b(?:sorry|admit)\b", nonliterals):
            violations.add((path, f"forbidden proof declaration {match[0].strip()}"))

    closure_seeds = selected if args.opening else seeds
    visited = set(closure_seeds)
    pending = deque(sorted(closure_seeds))
    while pending:
        path = pending.popleft()
        for name in header_imports(path):
            namespace = module_components(name)[0]
            if namespace in FORBIDDEN:
                violations.add((path, f"forbidden import {name}"))
                continue
            if namespace in CORE_ROOTS:
                continue
            resolved = sources(name)
            if not resolved:
                missing.add(name)
                if namespace == "Aleph" or path in selected:
                    violations.add((path, f"untracked import {name}"))
            if path in selected:
                src, _ = numbered_sources[path]
                in_tree = {p for p in resolved if p.is_relative_to(ALEPH)}
                if resolved and not in_tree:
                    violations.add((path, f"import outside Aleph {name}"))
                for target in resolved & numbered_sources.keys():
                    dst, _ = numbered_sources[target]
                    if src[0] == 0 and dst[0] == 1:
                        violations.add((path, f"cross-tree import {name}"))
                    if rung(dst) > rung(src):
                        violations.add((path, f"upward-rung import {name}"))
                    elif rung(dst) == rung(src) and src[0] == dst[0] and dst >= src:
                        violations.add((path, f"intra-rung import must precede importer {name}"))
            for target in sorted(resolved - visited):
                visited.add(target)
                pending.append(target)

    for path, message in sorted(violations):
        print(f"{path.relative_to(ROOT)}: {message}")
    print(f"Checked {len(closure_seeds)} Aleph sources, {len(visited - closure_seeds)} local dependencies "
          f"and {len(selected)} numbered files with strict rules.")
    if missing:
        print(f"{len(missing)} unavailable imports across the full closure.")
    return int(bool(violations))


if __name__ == "__main__":
    raise SystemExit(main())
