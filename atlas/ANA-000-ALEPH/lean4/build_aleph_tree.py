"""Regenerate `_aleph_tree.yaml` and `_aleph_tree.json` from the tree on disk.

Both manifests are emitted from ONE run over ONE tree state, with identical
schema (`aleph_address_tree_v1`, adapted from `fm/lean/Aleph/build_aleph_tree.py`),
identical counts, and a `file_inventory` that covers every file beneath
`atlas/ANA-000-ALEPH/lean4` exactly once (build artifacts under `.lake/` and
`__pycache__/` are excluded; they are not source files).

Regeneration command (from the repository root):

    python3 atlas/ANA-000-ALEPH/lean4/build_aleph_tree.py

Address scheme (adapted from `fm/lean/Aleph`):

- A Lean file directly under `AlephCore/` whose filename is
  `<address>.<Stem>.lean`, where `<address>` is one or more dot-separated
  integers (`0.2`, `1.0`, `0.10`, ...), is an address file.  Address files
  are nested in `tree` by the numeric components of the address; files that
  share an address are listed together at that leaf; the second address
  component selects the display rung via `rung_by_second_component`.
- The rung map is the `fm/lean/Aleph` map for second components `0`-`9`,
  extended by one entry, `"10": "R7"`, for the `0.10` address (the map's
  last two entries already map to `R7`).
- Lean files under the root without a numeric address (`AlephCore.lean`,
  `AlephCore/AlephCheckMain.lean`) are listed in `non_address_lean_modules`.
- `Historical/` is recorded separately in the `historical` section: its
  Lean files are historical records, not part of the build, and are also
  listed in `non_address_lean_modules` so no Lean file under the root is
  dropped from the address census.
- `external_lean` records every `.lean` file elsewhere under
  `atlas/ANA-000-ALEPH/` (outside this root), at least at root level, so no
  Lean file in the paper folder is silently dropped.  Those files are not
  part of this package and are not built by it.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
REPO = HERE.parents[2]
ROOT_REL = "atlas/ANA-000-ALEPH/lean4"
PAPER_REL = "atlas/ANA-000-ALEPH"

RUNG = {
    "0": "R0", "1": "R1", "2": "R4", "3": "R2", "4": "R5",
    "5": "R3", "6": "R6", "7": "R4", "8": "R7", "9": "R7",
    "10": "R7",
}
ADDRESS_RE = re.compile(r"^(\d+(?:\.\d+)*)\.([^.]+)\.lean$")
EXCLUDED_PARTS = {".lake", "__pycache__"}


def rel(path: Path) -> str:
    return path.relative_to(REPO).as_posix()


def main() -> int:
    all_files = sorted(
        p for p in HERE.rglob("*")
        if p.is_file() and not EXCLUDED_PARTS.intersection(p.parts))
    inventory = [rel(p) for p in all_files]
    lean_files = [p for p in all_files if p.suffix == ".lean"]

    core = HERE / "AlephCore"
    address: dict[str, list[dict]] = {}
    non_address: list[str] = []
    for path in lean_files:
        match = ADDRESS_RE.match(path.name) if path.parent == core else None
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

    historical_files = sorted(
        rel(p) for p in (HERE / "Historical").rglob("*.lean"))
    historical = {
        "root": f"{ROOT_REL}/Historical",
        "note": "Historical records; not part of the AlephCore build.",
        "lean_files": historical_files,
    }

    external_files = sorted(
        rel(p) for p in PAPER.rglob("*.lean")
        if not p.is_relative_to(HERE))
    external_lean = {
        "root": PAPER_REL,
        "excluded_root": ROOT_REL,
        "note": "Lean files elsewhere in the ANA-000-ALEPH paper folder, "
                "listed at root level; not part of this package's build.",
        "lean_files": external_files,
    }

    counts = {
        "address_files": sum(len(v) for v in address.values()),
        "address_nodes": len(address),
        "shared_addresses": sum(1 for v in address.values() if len(v) > 1),
        "non_address_lean_modules": len(non_address),
        "total_files": len(inventory),
        "historical_lean_files": len(historical_files),
        "external_lean_files": len(external_files),
    }
    manifest = {
        "schema": "aleph_address_tree_v1",
        "root": ROOT_REL,
        "notes": [
            "Every numeric-prefix Lean module under AlephCore/ is nested "
            "by the numeric components of its filename address.",
            "Files that share an address are listed together at that leaf; "
            "the second address component selects the display rung.",
            "Non-address Lean modules are listed separately, and "
            "file_inventory covers every file beneath the root, including "
            "this manifest; build artifacts (.lake/, __pycache__/) are "
            "excluded.",
            "historical records the Historical/ tree explicitly; its Lean "
            "files are historical records, not part of the build.",
            "external_lean records every Lean file elsewhere under "
            "atlas/ANA-000-ALEPH/ at root level, so no Lean file in the "
            "paper folder is dropped from the census.",
            "Regenerated by atlas/ANA-000-ALEPH/lean4/build_aleph_tree.py; "
            "the YAML and JSON editions are emitted by the same run over "
            "the same tree state and carry identical counts. The schema and "
            "generator are adapted from fm/lean/Aleph/build_aleph_tree.py.",
        ],
        "rung_by_second_component": RUNG,
        "counts": counts,
        "tree": tree,
        "non_address_lean_modules": non_address,
        "historical": historical,
        "external_lean": external_lean,
        "file_inventory": inventory,
    }

    (HERE / "_aleph_tree.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    (HERE / "_aleph_tree.yaml").write_text(dump_yaml(manifest), encoding="utf-8")
    print(f"address_files={counts['address_files']} "
          f"non_address={counts['non_address_lean_modules']} "
          f"historical={counts['historical_lean_files']} "
          f"external={counts['external_lean_files']} "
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
    # Top-level key order mirrors the fm/lean/Aleph YAML edition.
    order = ["schema", "root", "notes", "rung_by_second_component", "counts",
             "tree", "non_address_lean_modules", "historical",
             "external_lean", "file_inventory"]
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
