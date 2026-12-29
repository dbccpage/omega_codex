"""Regenerate `_aleph_tree.yaml` and `_aleph_tree.json` from the tree on disk.

Both manifests are emitted from ONE run over ONE tree state, with identical
schema (`aleph_address_tree_v1`), identical counts, and a `file_inventory`
that covers every file beneath `fm/lean/Aleph` exactly once.  The Sciences
annex (`Aleph/Sciences`) and the Mathlib-bound residue
(`Aleph/AlephExternal/Sciences`) are listed as non-address modules and are
additionally recorded, with an import class per Lean file, in the
`sciences_trees` section of both manifests.

Regeneration command (from the repository root):

    python3 fm/lean/Aleph/build_aleph_tree.py

Import classification (per Sciences Lean file, also in
`Sciences/TREE_REDUCTION.md`):

- Imports are the file's header imports, parsed with the same comment
  handling as `check_import_boundary.py` (nested block comments, line
  comments, `public`/`private`/`meta`/`all` modifiers).  This is syntactic
  header extraction, not elaboration; nothing is compiled.
- The transitive closure follows an import only when it resolves to
  exactly one `.lean` file under `fm/lean/` (module roots `fm/lean` and
  `fm/lean/Aleph`, the latter for `AlephExternal.*` names), using the
  aleph_ir component rule that dots inside a filename stay in that
  component (`Aleph.«0.0.0.0.4.Refinement»`).
- `MATHLIB_BOUND`: a forbidden root (`Mathlib`, `Batteries`, `Aesop`,
  `Qq`, `ProofWidgets`, `Plausible`, `LeanSearchClient`, `ImportGraph`)
  occurs anywhere in the resolved closure.
- `CORE_ONLY`: the closure resolves completely, contains no forbidden
  root, and every non-local import root is one of `Init`, `Lean`, `Std`
  (`Std` is not in `check_import_boundary.py`'s forbidden set; the two
  annex files importing it are named in `Sciences/TREE_REDUCTION.md`).
- `UNCHECKED`: the closure hits an import that resolves to zero or to
  several files under `fm/lean/` (typically bare names left over from
  the deleted `fm/lean/Sciences` tree).  A Mathlib import beyond an
  unresolved import cannot be excluded for such a file, so UNCHECKED
  never certifies core-only status.

At the base this generator was added, no Sciences closure leaves
`fm/lean/Aleph`, so resolving against the working tree under `fm/lean/`
and resolving against the tracked file list agree on all 170 Sciences
Lean files; that agreement is a checked fact about that base, not a
guarantee for later trees.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ALE = Path(__file__).resolve().parent
FM = ALE.parent
REPO = FM.parents[1]
ROOT_REL = "fm/lean/Aleph"

RUNG = {
    "0": "R0", "1": "R1", "2": "R4", "3": "R2", "4": "R5",
    "5": "R3", "6": "R6", "7": "R4", "8": "R7", "9": "R7",
}
FORBIDDEN = {
    "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
    "Plausible", "LeanSearchClient", "ImportGraph",
}
CORE_ROOTS = {"Init", "Lean", "Std"}
ADDRESS_RE = re.compile(r"^(\d+(?:\.\d+)*)\.([^.]+)\.lean$")


def rel(path: Path) -> str:
    return path.relative_to(REPO).as_posix()


# Strings and quoted names can contain sequences that resemble comment markers.
LEAN_TOKENS = re.compile(r'"(?:\\.|[^"\\])*"|«[^»]*»|/-|-/|--|\n', re.S)
COMMENT_TOKENS = re.compile(r'/-|-/|\n')
MODULE_NAME = re.compile(r'(?:(?:«[^»]+»|[^.\s«»]+)\.)*(?:«[^»]+»|[^.\s«»]+)')


def lean_code(source: str) -> str:
    """Mask line and nested block comments while preserving source positions."""
    source = source.removeprefix("\ufeff")
    output = []
    depth = 0
    pos = 0
    while True:
        token = (COMMENT_TOKENS if depth else LEAN_TOKENS).search(source, pos)
        stop = token.start() if token else len(source)
        chunk = source[pos:stop]
        output.append(" " * len(chunk) if depth else chunk)
        if token is None:
            break
        marker = token[0]
        pos = token.end()
        if marker == "/-":
            depth += 1
            output.append("  ")
        elif marker == "-/" and depth:
            depth -= 1
            output.append("  ")
        elif marker == "--" and not depth:
            stop = source.find("\n", pos)
            pos = len(source) if stop == -1 else stop
            output.append(" " * (pos - token.start()))
        else:
            output.append(marker)
    return "".join(output)


def header_imports(path: Path) -> list[str]:
    """Read the import header, including quoted module components."""
    names = []
    source = path.read_text(encoding="utf-8")
    for line in lean_code(source).splitlines():
        line = line.strip()
        if line in {"", "module", "prelude"}:
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)", line)
        if not match:
            break
        names.extend(MODULE_NAME.findall(match[1]))
    return names


def module_components(name: str) -> tuple[str, ...]:
    parts, current, quoted = [], [], False
    for char in name:
        if char == "«" and not quoted:
            quoted = True
            continue
        if char == "»" and quoted:
            quoted = False
            continue
        if char == "." and not quoted:
            if current:
                parts.append("".join(current))
            current = []
            continue
        current.append(char)
    if current:
        parts.append("".join(current))
    return tuple(parts)


def canon(name: str) -> tuple[str, ...]:
    return module_components(name)


def build_module_map() -> dict[tuple[str, ...], list[str]]:
    """Module name -> tracked-style paths, from the working tree under fm/lean."""
    modmap: dict[tuple[str, ...], list[str]] = {}
    for path in sorted(FM.rglob("*.lean")):
        for base in (FM, ALE):
            if path.is_relative_to(base):
                parts = tuple(path.relative_to(base).with_suffix("").parts)
                modmap.setdefault(parts, []).append(rel(path))
    return modmap


def classify(start: Path, modmap) -> tuple[str, bool]:
    """(class, direct_mathlib) for one Lean file, per the module docstring."""
    seen: set[str] = set()
    stack = [rel(start)]
    unresolved = False
    forbidden = False
    direct_mathlib = False
    contents: dict[str, list[str]] = {}

    def imports_of(repo_path: str) -> list[str]:
        if repo_path not in contents:
            contents[repo_path] = header_imports(REPO / repo_path)
        return contents[repo_path]

    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        for imp in imports_of(cur):
            root = imp.split(".")[0].strip("«»")
            if root in FORBIDDEN:
                forbidden = True
                if cur == rel(start) and root == "Mathlib":
                    direct_mathlib = True
                continue
            if root in CORE_ROOTS:
                continue
            cands = modmap.get(canon(imp), [])
            if len(cands) == 1:
                if cands[0] not in seen:
                    stack.append(cands[0])
            else:
                unresolved = True
    if forbidden:
        return "MATHLIB_BOUND", direct_mathlib
    if unresolved:
        return "UNCHECKED", direct_mathlib
    return "CORE_ONLY", direct_mathlib


def main() -> int:
    all_files = sorted(
        p for p in ALE.rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    inventory = [rel(p) for p in all_files]
    lean_files = [p for p in all_files if p.suffix == ".lean"]

    address: dict[str, list[dict]] = {}
    non_address: list[str] = []
    for path in lean_files:
        match = ADDRESS_RE.match(path.name) if path.parent == ALE else None
        if match:
            address.setdefault(match.group(1), []).append(
                {"stem": match.group(2), "file": rel(path)})
        else:
            non_address.append(rel(path))
    non_address.sort()

    tree: dict = {}
    for addr in sorted(address, key=lambda a: [int(x) for x in a.split(".")]):
        node = tree
        parts = addr.split(".")
        for part in parts[:-1]:
            node = node.setdefault(part, {"children": {}})["children"]
        leaf = {"address": addr, "rung": RUNG[parts[1]], "files": address[addr]}
        node[parts[-1]] = leaf

    modmap = build_module_map()
    sciences_trees = {}
    for key, sub in (("annex", "Sciences"),
                     ("external_residue", "AlephExternal/Sciences")):
        rows = []
        for path in sorted((ALE / sub).rglob("*.lean")):
            cls, direct = classify(path, modmap)
            rows.append({"file": rel(path), "class": cls,
                         "direct_mathlib_import": direct})
        sciences_trees[key] = {
            "root": f"{ROOT_REL}/{sub}",
            "lean_files": rows,
        }

    counts = {
        "address_files": sum(len(v) for v in address.values()),
        "address_nodes": len(address),
        "shared_addresses": sum(1 for v in address.values() if len(v) > 1),
        "non_address_lean_modules": len(non_address),
        "total_files": len(inventory),
        "sciences_annex_lean_files": len(sciences_trees["annex"]["lean_files"]),
        "sciences_external_lean_files":
            len(sciences_trees["external_residue"]["lean_files"]),
    }
    manifest = {
        "schema": "aleph_address_tree_v1",
        "root": ROOT_REL,
        "notes": [
            "Every numeric-prefix Lean module is nested by the numeric "
            "components of its filename address.",
            "Files that share an address are listed together at that leaf; "
            "the second address component selects the display rung.",
            "Non-address Lean modules are listed separately, and "
            "file_inventory covers every file beneath the root, including "
            "this manifest.",
            "sciences_trees records the two Sciences trees explicitly, "
            "with an import class per Lean file; see "
            "Sciences/TREE_REDUCTION.md for method, census and verdicts.",
            "Regenerated by fm/lean/Aleph/build_aleph_tree.py; the YAML "
            "and JSON editions are emitted by the same run over the same "
            "tree state and carry identical counts.",
        ],
        "rung_by_second_component": RUNG,
        "counts": counts,
        "tree": tree,
        "non_address_lean_modules": non_address,
        "sciences_trees": sciences_trees,
        "file_inventory": inventory,
    }

    (ALE / "_aleph_tree.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    (ALE / "_aleph_tree.yaml").write_text(dump_yaml(manifest), encoding="utf-8")
    print(f"address_files={counts['address_files']} "
          f"non_address={counts['non_address_lean_modules']} "
          f"total_files={counts['total_files']}")
    return 0


def _yaml_scalar(value) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    text = str(value)
    if re.fullmatch(r"[A-Za-z0-9_./«»-]+", text) and not text[0].isdigit():
        return text
    return "'" + text.replace("'", "''") + "'"


def _yaml_lines(value, indent: int) -> list[str]:
    pad = "  " * indent
    lines: list[str] = []
    if isinstance(value, dict):
        for key, item in value.items():
            k = _yaml_scalar(key)
            if isinstance(item, (dict, list)) and item:
                lines.append(f"{pad}{k}:")
                lines.extend(_yaml_lines(item, indent + 1))
            elif isinstance(item, (dict, list)):
                lines.append(f"{pad}{k}: {'{}' if isinstance(item, dict) else '[]'}")
            else:
                lines.append(f"{pad}{k}: {_yaml_scalar(item)}")
    elif isinstance(value, list):
        for item in value:
            if isinstance(item, dict):
                sub = _yaml_lines(item, indent + 1)
                lines.append(f"{pad}- " + sub[0].strip())
                lines.extend(sub[1:])
            elif isinstance(item, list):
                sub = _yaml_lines(item, indent + 1)
                lines.append(f"{pad}-")
                lines.extend(sub)
            else:
                lines.append(f"{pad}- {_yaml_scalar(item)}")
    return lines


def dump_yaml(manifest: dict) -> str:
    # Top-level key order mirrors the historical YAML edition.
    order = ["schema", "root", "notes", "rung_by_second_component", "counts",
             "tree", "non_address_lean_modules", "sciences_trees",
             "file_inventory"]
    lines: list[str] = []
    for key in order:
        item = manifest[key]
        if isinstance(item, (dict, list)) and item:
            lines.append(f"{key}:")
            lines.extend(_yaml_lines(item, 1))
        else:
            lines.append(f"{key}: {_yaml_scalar(item)}")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    sys.exit(main())
