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

Module-identity and import-header parsing reuse AlephIR's
`omega_engine/alephir/aleph_ir/domain/module_identity.py`.

Address-tree rules:

- Numeric root filenames match `ADDRESS_RE` (`<digits>.<digits>....<stem>.lean`)
  with at least two numeric components and a second component present in `RUNG`.
- Nodes in `tree` may contain both `files` and `children`, so parent and
  descendant addresses coexist in any insertion order without overwriting
  descendants or dropping files.
- Root `.lean` files starting with a digit that fail the address or rung check
  are surfaced in `malformed_address_lean_modules` and placed in
  `non_address_lean_modules` (with `numeric_enumerated: false`, `address: null`).

Import classification (syntactic header import closure — NOT compilation):

- Header imports are parsed via AlephIR `parse_import_facts` (nested block
  comments, line comments, raw strings, quoted module names, and
  `public`/`private`/`meta`/`all` modifiers).
- The transitive closure follows an import only when it resolves to exactly
  one `.lean` file under `fm/lean/` (module roots `fm/lean` and
  `fm/lean/Aleph`, the latter for `AlephExternal.*` names), using AlephIR's
  component rule that dots inside a filename stay in that component.
- `MATHLIB_BOUND`: any forbidden root (`Mathlib`, `Batteries`, `Aesop`, `Qq`,
  `ProofWidgets`, `Plausible`, `LeanSearchClient`, `ImportGraph`) occurs
  anywhere in the resolved closure.
- `UNRESOLVED`: the closure hits an import resolving to zero or multiple files
  under `fm/lean/`, or a header parse anomaly occurs (`anomalies > 0`).
  Mathlib or host dependencies beyond an unresolved import cannot be excluded.
- `LEAN_HOST_BOUND`: the closure resolves completely with zero parse anomalies,
  no forbidden roots, and imports `Lean` (host/metaprogramming dependency).
- `STD_BOUND`: the closure resolves completely with zero parse anomalies, no
  forbidden or `Lean` roots, and imports `Std`.
- `INIT_ONLY`: the closure resolves completely with zero parse anomalies, no
  forbidden, `Lean`, or `Std` roots (only `Init` and resolved local modules).

These labels classify syntactic header imports only; they do not certify
elaboration or Lean kernel verification.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

ALE = Path(__file__).resolve().parent
FM = ALE.parent
REPO = FM.parents[1]
ROOT_REL = "fm/lean/Aleph"
MANIFEST_REL = f"{ROOT_REL}/_aleph_tree.json"

_ALEPHIR_ROOT = REPO / "omega_engine" / "alephir"
if str(_ALEPHIR_ROOT) not in sys.path:
    sys.path.insert(0, str(_ALEPHIR_ROOT))

from aleph_ir.domain.module_identity import (  # noqa: E402
    canon_module,
    components_from_relpath,
    display_module,
    module_components,
    parse_import_facts,
)

RUNG = {
    "0": "R0", "1": "R1", "2": "R4", "3": "R2", "4": "R5",
    "5": "R3", "6": "R6", "7": "R4", "8": "R7", "9": "R7",
}
FORBIDDEN = {
    "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
    "Plausible", "LeanSearchClient", "ImportGraph",
}
INIT_ROOTS = {"Init"}
STD_ROOTS = {"Std"}
LEAN_HOST_ROOTS = {"Lean"}
CORE_ROOTS = INIT_ROOTS | STD_ROOTS | LEAN_HOST_ROOTS
ADDRESS_RE = re.compile(r"^(\d+(?:\.\d+)*)\.([^.]+)\.lean$")
BOUNDARY_CLASSES = (
    "INIT_ONLY",
    "STD_BOUND",
    "LEAN_HOST_BOUND",
    "MATHLIB_BOUND",
    "UNRESOLVED",
)


def rel(path: Path, repo_root: Path = REPO) -> str:
    return path.relative_to(repo_root).as_posix()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


# Strings and quoted names can contain sequences that resemble comment markers.
LEAN_TOKENS = re.compile(r'"(?:\\.|[^"\\])*"|«[^»]*»|/-|-/|--|\n', re.S)
COMMENT_TOKENS = re.compile(r"/-|-/|\n")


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


def header_import_facts(path: Path) -> tuple[list[str], int]:
    """Read header imports and parse-anomaly count via AlephIR's module_identity."""
    source = path.read_text(encoding="utf-8")
    targets, _modifiers, anomalies = parse_import_facts(source, lean_header_only=True)
    return targets, anomalies


def header_imports(path: Path) -> list[str]:
    """Read the import header, including quoted module components."""
    targets, _anomalies = header_import_facts(path)
    return targets


def canon(name: str) -> str:
    return canon_module(name)


def parse_address_filename(
    filename: str, rung_map: dict[str, str] = RUNG
) -> tuple[str, str, str] | None:
    """Return `(address, stem, rung)` for a valid root numeric filename, else `None`."""
    match = ADDRESS_RE.match(filename)
    if match is None:
        return None
    addr, stem = match.group(1), match.group(2)
    parts = addr.split(".")
    if len(parts) < 2 or parts[1] not in rung_map:
        return None
    return addr, stem, rung_map[parts[1]]


def build_address_tree(
    address_map: dict[str, list[dict]], rung_map: dict[str, str] = RUNG
) -> dict:
    """Build nested address tree preserving both `files` and `children` on shared prefixes."""
    tree: dict = {}
    for addr in sorted(address_map, key=lambda a: tuple(int(x) for x in a.split("."))):
        parts = addr.split(".")
        if not parts or any(not p.isdigit() for p in parts):
            raise ValueError(f"Malformed address: {addr!r}")
        if len(parts) < 2:
            raise ValueError(f"Address requires at least 2 components: {addr!r}")
        if parts[1] not in rung_map:
            raise ValueError(f"Unsupported rung component {parts[1]!r} in address {addr!r}")
        cursor = tree
        for part in parts[:-1]:
            parent = cursor.setdefault(part, {"children": {}})
            cursor = parent.setdefault("children", {})
        leaf = cursor.setdefault(parts[-1], {})
        leaf["address"] = addr
        leaf["rung"] = rung_map[parts[1]]
        leaf["files"] = sorted(
            address_map[addr], key=lambda item: (item["stem"], item["file"])
        )
    return tree


def build_module_map(
    repo_root: Path = REPO, fm_root: Path | None = None, aleph_root: Path | None = None
) -> dict[str, list[str]]:
    """Canonical module key -> relative paths, from the working tree under `fm/lean`."""
    fm_dir = FM if fm_root is None else fm_root
    ale_dir = ALE if aleph_root is None else aleph_root
    modmap: dict[str, list[str]] = {}
    for path in sorted(fm_dir.rglob("*.lean")):
        if "__pycache__" in path.parts:
            continue
        rpath = rel(path, repo_root)
        for base in (fm_dir, ale_dir):
            if path.is_relative_to(base):
                rel_mod = path.relative_to(base).as_posix()
                key = canon_module(display_module(components_from_relpath(rel_mod)))
                bucket = modmap.setdefault(key, [])
                if rpath not in bucket:
                    bucket.append(rpath)
    return modmap


def classify_closure(
    start: Path,
    modmap: dict[str, list[str]],
    repo_root: Path = REPO,
    cache: dict[str, tuple[list[str], int]] | None = None,
) -> dict:
    """Classify one Lean file's syntactic header import closure (not compiled)."""
    seen: set[str] = set()
    start_rel = rel(start, repo_root)
    stack = [start_rel]
    unresolved = False
    forbidden = False
    has_lean_host = False
    has_std = False
    direct_mathlib = False
    parse_anomalies = 0
    external_roots: set[str] = set()
    contents = {} if cache is None else cache

    def facts_of(repo_path: str) -> tuple[list[str], int]:
        if repo_path not in contents:
            contents[repo_path] = header_import_facts(repo_root / repo_path)
        return contents[repo_path]

    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        imports, anomalies = facts_of(cur)
        if anomalies > 0:
            parse_anomalies += anomalies
        for imp in imports:
            comps = module_components(imp)
            if not comps:
                unresolved = True
                continue
            root = comps[0]
            if root in FORBIDDEN:
                forbidden = True
                external_roots.add(root)
                if cur == start_rel and root == "Mathlib":
                    direct_mathlib = True
                continue
            if root in INIT_ROOTS:
                external_roots.add(root)
                continue
            if root in STD_ROOTS:
                has_std = True
                external_roots.add(root)
                continue
            if root in LEAN_HOST_ROOTS:
                has_lean_host = True
                external_roots.add(root)
                continue
            cands = modmap.get(canon_module(imp), [])
            if len(cands) == 1:
                if cands[0] not in seen:
                    stack.append(cands[0])
            else:
                unresolved = True
                external_roots.add(f"unresolved:{root}")

    if forbidden:
        cls = "MATHLIB_BOUND"
    elif unresolved or parse_anomalies > 0:
        cls = "UNRESOLVED"
    elif has_lean_host:
        cls = "LEAN_HOST_BOUND"
    elif has_std:
        cls = "STD_BOUND"
    else:
        cls = "INIT_ONLY"

    return {
        "class": cls,
        "direct_mathlib_import": direct_mathlib,
        "external_roots": sorted(external_roots),
        "parse_anomalies": parse_anomalies,
    }


def classify(start: Path, modmap: dict[str, list[str]]) -> tuple[str, bool]:
    """`(class, direct_mathlib)` syntactic closure classification wrapper."""
    result = classify_closure(start, modmap)
    return result["class"], result["direct_mathlib_import"]


def build_manifest(
    repo_root: Path = REPO,
    fm_root: Path | None = None,
    aleph_root: Path | None = None,
    root_rel: str = ROOT_REL,
) -> dict:
    """Build the full `aleph_address_tree_v2` manifest dictionary without writing."""
    fm_dir = (repo_root / "fm" / "lean") if fm_root is None else fm_root
    ale_dir = (repo_root / root_rel) if aleph_root is None else aleph_root
    manifest_rel = f"{root_rel}/_aleph_tree.json"
    manifest_path = ale_dir / "_aleph_tree.json"

    all_files = sorted(
        p for p in ale_dir.rglob("*") if p.is_file() and "__pycache__" not in p.parts
    )
    lean_files = [p for p in all_files if p.suffix == ".lean"]

    inventory: list[dict] = []
    address: dict[str, list[dict]] = {}
    non_address: list[str] = []
    malformed_address: list[str] = []
    non_lean_count = 0

    for path in all_files:
        rpath = rel(path, repo_root)
        is_lean = path.suffix == ".lean"
        if not is_lean:
            non_lean_count += 1
        parsed = parse_address_filename(path.name) if (is_lean and path.parent == ale_dir) else None
        if is_lean:
            if parsed is not None:
                addr, stem, _rung = parsed
                address.setdefault(addr, []).append({"stem": stem, "file": rpath})
            else:
                non_address.append(rpath)
                if path.parent == ale_dir and path.name[:1].isdigit():
                    malformed_address.append(rpath)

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
                "numeric_enumerated": parsed is not None,
                "address": parsed[0] if parsed is not None else None,
            })

    if not any(e["path"] == manifest_rel for e in inventory):
        inventory.append({
            "path": manifest_rel,
            "filename": "_aleph_tree.json",
            "byte_size": None,
            "sha256": None,
            "numeric_enumerated": False,
            "address": None,
            "self_manifest": True,
        })
        non_lean_count += 1
    inventory.sort(key=lambda e: e["path"])

    non_address.sort()
    malformed_address.sort()
    tree = build_address_tree(address)

    modmap = build_module_map(repo_root=repo_root, fm_root=fm_dir, aleph_root=ale_dir)
    header_cache: dict[str, tuple[list[str], int]] = {}
    sciences_trees = {}
    for key, sub in (("annex", "Sciences"), ("external_residue", "AlephExternal/Sciences")):
        rows = []
        sub_dir = ale_dir / sub
        if sub_dir.is_dir():
            for path in sorted(sub_dir.rglob("*.lean")):
                if "__pycache__" in path.parts:
                    continue
                res = classify_closure(path, modmap, repo_root=repo_root, cache=header_cache)
                rows.append({
                    "file": rel(path, repo_root),
                    "class": res["class"],
                    "direct_mathlib_import": res["direct_mathlib_import"],
                    "external_roots": res["external_roots"],
                    "parse_anomalies": res["parse_anomalies"],
                })
        sciences_trees[key] = {
            "root": f"{root_rel}/{sub}",
            "lean_files": rows,
        }

    boundary_by_subdir: dict[str, Counter] = {}
    boundary_totals: Counter = Counter()
    for path in lean_files:
        rel_sub = path.relative_to(ale_dir).parts
        bucket = rel_sub[0] if len(rel_sub) > 1 else "<root>"
        res = classify_closure(path, modmap, repo_root=repo_root, cache=header_cache)
        boundary_by_subdir.setdefault(bucket, Counter())[res["class"]] += 1
        boundary_totals[res["class"]] += 1

    kernel_boundary_summary = {
        "classification_method": "syntactic_header_import_closure_not_compiled",
        "totals": {k: boundary_totals.get(k, 0) for k in BOUNDARY_CLASSES},
        "by_subdir": {
            sub: {k: cnt.get(k, 0) for k in BOUNDARY_CLASSES}
            for sub, cnt in sorted(boundary_by_subdir.items())
        },
    }

    def count_sub_lean(sub: str) -> int:
        sub_dir = ale_dir / sub
        return sum(1 for p in lean_files if p.is_relative_to(sub_dir)) if sub_dir.is_dir() else 0

    address_file_count = sum(len(v) for v in address.values())
    counts = {
        "address_files": address_file_count,
        "numeric_enumerated_files": address_file_count,
        "address_nodes": len(address),
        "shared_addresses": sum(1 for v in address.values() if len(v) > 1),
        "non_address_lean_modules": len(non_address),
        "unenumerated_lean_files": len(non_address),
        "malformed_address_lean_modules": len(malformed_address),
        "non_lean_files": non_lean_count,
        "total_files": len(inventory),
        "sciences_annex_lean_files": len(sciences_trees["annex"]["lean_files"]),
        "sciences_external_lean_files": len(sciences_trees["external_residue"]["lean_files"]),
        "sciences2_lean_files": count_sub_lean("Sciences2"),
        "sciences_tfqm_paper_lean_files": count_sub_lean("SciencesTFQMPaper"),
        "witnessed_difference_lean_files": count_sub_lean("WitnessedDifference"),
    }
    return {
        "schema": "aleph_address_tree_v2",
        "root": root_rel,
        "notes": [
            "Every valid numeric-prefix Lean module is nested by the numeric "
            "components of its filename address; nodes may carry both files "
            "and children.",
            "Files that share an address are listed together at that leaf; "
            "the second address component selects the display rung from RUNG.",
            "Non-address Lean modules are listed separately, and "
            "file_inventory covers every surviving file beneath the root "
            "(excluding __pycache__), including this manifest, with path, "
            "filename, byte_size, sha256, numeric_enumerated, and address.",
            "Hashing self-reference exception: all non-manifest entries carry "
            "verified byte_size and sha256; _aleph_tree.json itself sets "
            "byte_size=null, sha256=null, self_manifest=true to avoid circular "
            "self-hashing.",
            "Import classifications (INIT_ONLY, STD_BOUND, LEAN_HOST_BOUND, "
            "MATHLIB_BOUND, UNRESOLVED) are syntactic header import closures "
            "reusing AlephIR module_identity; they do not certify Lean "
            "compilation or elaboration.",
            "Regenerated by fm/lean/Aleph/build_aleph_tree.py (JSON only; "
            "_aleph_tree.yaml has been retired).",
        ],
        "rung_by_second_component": RUNG,
        "counts": counts,
        "tree": tree,
        "non_address_lean_modules": non_address,
        "malformed_address_lean_modules": malformed_address,
        "sciences_trees": sciences_trees,
        "kernel_boundary_summary": kernel_boundary_summary,
        "file_inventory": inventory,
    }


def write_manifest(
    repo_root: Path = REPO,
    fm_root: Path | None = None,
    aleph_root: Path | None = None,
    root_rel: str = ROOT_REL,
) -> dict:
    """Build and write `_aleph_tree.json` deterministically (UTF-8, LF)."""
    ale_dir = (repo_root / root_rel) if aleph_root is None else aleph_root
    manifest_path = ale_dir / "_aleph_tree.json"
    manifest = build_manifest(
        repo_root=repo_root,
        fm_root=fm_root,
        aleph_root=ale_dir,
        root_rel=root_rel,
    )
    payload = json.dumps(manifest, indent=2) + "\n"
    manifest_path.write_bytes(payload.encode("utf-8"))
    return manifest


def main() -> int:
    manifest = write_manifest()
    counts = manifest["counts"]
    print(
        f"address_files={counts['address_files']} "
        f"non_address={counts['non_address_lean_modules']} "
        f"malformed={counts['malformed_address_lean_modules']} "
        f"non_lean={counts['non_lean_files']} "
        f"total_files={counts['total_files']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
