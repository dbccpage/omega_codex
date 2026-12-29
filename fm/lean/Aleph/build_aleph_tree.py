"""Regenerate canonical `_aleph_tree.json` from the tree on disk.

Emits JSON only (`_aleph_tree.yaml` has been retired) with schema
`aleph_address_tree_v2` (preserving all `aleph_address_tree_v1` top-level
keys and metadata), and a `file_inventory` object for every surviving file
beneath `fm/lean/Aleph` (excluding `__pycache__`) recording `path`,
`filename`, `byte_size`, `sha256`, `numeric_enumerated`, and `address`.
For `_aleph_tree.json` itself, `byte_size` and `sha256` are `null` with
`self_manifest: true` to avoid circular self-hashing while maintaining 100%
filesystem-to-JSON path coverage.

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
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ALE = Path(__file__).resolve().parent
FM = ALE.parent
REPO = FM.parents[1]
ROOT_REL = "fm/lean/Aleph"
MANIFEST_REL = f"{ROOT_REL}/_aleph_tree.json"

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


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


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
        p for p in ALE.rglob("*") if p.is_file() and "__pycache__" not in p.parts
    )
    lean_files = [p for p in all_files if p.suffix == ".lean"]
    manifest_path = ALE / "_aleph_tree.json"

    inventory: list[dict] = []
    address: dict[str, list[dict]] = {}
    non_address: list[str] = []
    non_lean_count = 0

    for path in all_files:
        rpath = rel(path)
        is_lean = path.suffix == ".lean"
        if not is_lean:
            non_lean_count += 1
        match = ADDRESS_RE.match(path.name) if (is_lean and path.parent == ALE) else None
        if is_lean:
            if match:
                address.setdefault(match.group(1), []).append(
                    {"stem": match.group(2), "file": rpath}
                )
            else:
                non_address.append(rpath)

        if path == manifest_path:
            inventory.append({
                "path": rpath,
                "filename": path.name,
                "byte_size": None,
                "sha256": None,
                "numeric_enumerated": False,
                "address": None,
                "self_manifest": True,
            })
        else:
            inventory.append({
                "path": rpath,
                "filename": path.name,
                "byte_size": path.stat().st_size,
                "sha256": sha256_file(path),
                "numeric_enumerated": bool(match),
                "address": match.group(1) if match else None,
            })

    # Ensure the manifest itself is inventoried even on a clean first run.
    if not any(e["path"] == MANIFEST_REL for e in inventory):
        inventory.append({
            "path": MANIFEST_REL,
            "filename": "_aleph_tree.json",
            "byte_size": None,
            "sha256": None,
            "numeric_enumerated": False,
            "address": None,
            "self_manifest": True,
        })
        inventory.sort(key=lambda e: e["path"])
        non_lean_count += 1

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
        sub_dir = ALE / sub
        if sub_dir.is_dir():
            for path in sorted(sub_dir.rglob("*.lean")):
                cls, direct = classify(path, modmap)
                rows.append({"file": rel(path), "class": cls,
                             "direct_mathlib_import": direct})
        sciences_trees[key] = {
            "root": f"{ROOT_REL}/{sub}",
            "lean_files": rows,
        }

    def count_sub_lean(sub: str) -> int:
        sub_dir = ALE / sub
        return sum(1 for p in lean_files if p.is_relative_to(sub_dir)) if sub_dir.is_dir() else 0

    address_file_count = sum(len(v) for v in address.values())
    counts = {
        "address_files": address_file_count,
        "numeric_enumerated_files": address_file_count,
        "address_nodes": len(address),
        "shared_addresses": sum(1 for v in address.values() if len(v) > 1),
        "non_address_lean_modules": len(non_address),
        "unenumerated_lean_files": len(non_address),
        "non_lean_files": non_lean_count,
        "total_files": len(inventory),
        "sciences_annex_lean_files": len(sciences_trees["annex"]["lean_files"]),
        "sciences_external_lean_files":
            len(sciences_trees["external_residue"]["lean_files"]),
        "sciences2_lean_files": count_sub_lean("Sciences2"),
        "sciences_tfqm_paper_lean_files": count_sub_lean("SciencesTFQMPaper"),
        "witnessed_difference_lean_files": count_sub_lean("WitnessedDifference"),
    }
    manifest = {
        "schema": "aleph_address_tree_v2",
        "root": ROOT_REL,
        "notes": [
            "Every numeric-prefix Lean module is nested by the numeric "
            "components of its filename address.",
            "Files that share an address are listed together at that leaf; "
            "the second address component selects the display rung.",
            "Non-address Lean modules are listed separately, and "
            "file_inventory covers every surviving file beneath the root "
            "(excluding __pycache__), including this manifest, with path, "
            "filename, byte_size, sha256, numeric_enumerated, and address.",
            "For _aleph_tree.json itself, byte_size and sha256 are null with "
            "self_manifest=true to avoid circular self-hashing.",
            "sciences_trees records the two Sciences trees explicitly, "
            "with an import class per Lean file; see "
            "Sciences/TREE_REDUCTION.md for method, census and verdicts.",
            "Regenerated by fm/lean/Aleph/build_aleph_tree.py (JSON only; "
            "_aleph_tree.yaml has been retired).",
        ],
        "rung_by_second_component": RUNG,
        "counts": counts,
        "tree": tree,
        "non_address_lean_modules": non_address,
        "sciences_trees": sciences_trees,
        "file_inventory": inventory,
    }

    manifest_path.write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )
    print(f"address_files={counts['address_files']} "
          f"non_address={counts['non_address_lean_modules']} "
          f"non_lean={counts['non_lean_files']} "
          f"total_files={counts['total_files']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
