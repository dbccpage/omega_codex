"""Audit the source and score of the five-theorem GRH contest entry. No compilation is performed."""
import argparse
import hashlib
import json
import os
import re
import runpy
import subprocess
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[2]
PROJECT = LAB / "lean4/grh-compact"
SOURCE_TREE = "6d1a5e54c90781060c3af73ccf28e1ff3e733569"
STATEMENTS_SHA256 = "79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf"
COUNTER_SHA256 = "ab2282389e5648fa171f667d67691159274a21d5f749cd3e639dabd158506150"
OFFICIAL_SHA256 = "260dfc663e2f013bcb3b09d63328dc61f4ab74c34a758b4ac23abeaadeb6903e"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"

# The public names and nullary proposition types in the challenge's harness/judge.json.
TARGETS = {
    "riemannHypothesis": "RiemannHypothesis",
    "riemannZeta_eq_zero_re": "RiemannZetaZerosOnLine",
    "LFunction_ne_zero_of_half_lt_re": "DirichletLNonvanishingRightOfHalf",
    "LFunction_eq_zero_re": "DirichletLZerosOnLine",
    "LFunction_eq_zero_re_of_isPrimitive": "PrimitiveDirichletLZerosOnLine",
}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_object(kind, data):
    return hashlib.sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).digest()


def source_tree(directory):
    """Hash the on-disk source using Git's tree format, independent of the staging area."""
    entries = []
    for path in directory.iterdir():
        name = os.fsencode(path.name)
        if path.is_symlink():
            raise ValueError(f"linked source: {path}")
        if path.is_dir():
            entries.append((name + b"/", b"40000 " + name + b"\0" + source_tree(path)))
        elif path.is_file():
            mode = b"100755 " if path.stat().st_mode & 0o100 else b"100644 "
            entries.append((name, mode + name + b"\0" + git_object(b"blob", path.read_bytes())))
        else:
            raise ValueError(f"unexpected source entry: {path}")
    return git_object(b"tree", b"".join(entry for _, entry in sorted(entries)))


def count_sources(src, rules):
    """Walk packed Lean import headers with the published lexer's rules."""
    seen, trusted, pending = set(), set(), ["Main"]
    totals = dict(score=0, code_lines=0, lines_over_100=0, code_characters=0, physical_lines=0)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        path = src.joinpath(*module.split(".")).with_suffix(".lean")
        if not path.is_file() or not path.resolve().is_relative_to(src.resolve()):
            raise ValueError(f"missing or external project source: {module}")
        seen.add(module)
        stat = rules["stat_file"](path)
        totals["score"] += stat["score"]
        totals["code_lines"] += stat["code"]
        totals["lines_over_100"] += stat["long"]
        totals["code_characters"] += stat["chars"]
        totals["physical_lines"] += stat["physical"]
        for dep in rules["parse_imports"](stat["stripped"]):
            if dep in rules["TRUSTED_MODULES"] or dep.partition(".")[0] in rules["EXTERNAL_ROOTS"]:
                trusted.add(dep)
            else:
                pending.append(dep)
    return dict(**totals, files=len(seen), width=rules["WIDTH"]), seen, trusted


def check_targets(main):
    declarations = re.findall(r"\btheorem\s+(\w+)\s*:\s*(\w+)\s*:=", main)
    if len(declarations) != len(TARGETS) or dict(declarations) != TARGETS:
        raise ValueError("the five endpoint names and types differ from harness/judge.json")


def audit(project=PROJECT):
    src = project / "src"
    scorer = PROJECT / "tools/leaderboard_count.py"
    if sha256(scorer) != COUNTER_SHA256:
        raise ValueError("the source counter differs from the pinned entry")
    if sha256(src / "Statements.lean") != STATEMENTS_SHA256:
        raise ValueError("the trusted Statements module differs from the challenge")
    manifest = json.loads((project / "lake-manifest.json").read_bytes())
    mathlib = [p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"]
    if mathlib != [MATHLIB] or (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0":
        raise ValueError("the toolchain or Mathlib revision differs from the challenge")

    rules = runpy.run_path(str(scorer))
    check_targets(rules["strip_comments"]((src / "Main.lean").read_text(encoding="utf-8")))
    tree = source_tree(src).hex()
    if tree != SOURCE_TREE:
        raise ValueError(f"unexpected proof source tree {tree}")
    counts, reached, trusted = count_sources(src, rules)
    modules = {".".join(p.relative_to(src).with_suffix("").parts) for p in src.rglob("*.lean")}
    if modules != reached | {"Statements"} or trusted != {"Mathlib", "Statements"}:
        raise ValueError("the Main import closure differs from the published entry")
    if counts["score"] != 49372:
        raise ValueError(f"score differs from the verified leaderboard entry: {counts['score']}")
    return dict(source_tree=tree, statements_sha256=STATEMENTS_SHA256, trusted_imports=sorted(trusted),
                local_modules=len(modules), declared_endpoints=TARGETS, count=counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--official-counter", type=Path,
                        help="also compare the official pinned scripts/count_lines.py on this source")
    args = parser.parse_args()
    result = audit()
    if args.official_counter:
        if sha256(args.official_counter) != OFFICIAL_SHA256:
            raise ValueError("official counter digest mismatch")
        official = json.loads(subprocess.check_output(
            [sys.executable, "-I", "-B", str(args.official_counter), str(PROJECT / "src"), "--json"]))
        for key in ("score", "files", "code_lines", "lines_over_100", "physical_lines", "width"):
            if result["count"][key] != official[key]:
                raise ValueError(f"official counter disagrees about {key}")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
