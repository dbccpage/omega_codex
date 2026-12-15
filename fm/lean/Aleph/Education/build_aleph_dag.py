#!/usr/bin/env python3
"""Build the Aleph module DAG.

The node, edge, rung, and audit fields follow anomalon_cosmos_dag_v2
(the retired TheLibraryOfBabel/cosmos_dag census), narrowed to the Lean
modules that actually live in this package:

  fm/lean/Aleph.lean
  fm/lean/Aleph/**/*.lean

Edges are header imports only. A formal edge runs from the imported
module to the importer, which is the direction a topological order has
to respect. External edges are imports whose targets are not Aleph
modules. Declaration names are read from comment-stripped source.
"""

from __future__ import annotations

import collections
import hashlib
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[4]
FM_LEAN = REPO_ROOT / "fm" / "lean"
ALEPH_DIR = FM_LEAN / "Aleph"
AGGREGATE = FM_LEAN / "Aleph.lean"
OUT_PATH = Path(__file__).resolve().parent / "aleph_dag.json"
ADDRESS_TREE_PATH = ALEPH_DIR / "_aleph_tree.json"
EXTERNAL_MATH = ALEPH_DIR / "AlephExternal"

RUNGS = [
    ("R0", "No-Thing-Ness <> & Pre-Genesis", "Empty mark <>, ends, d2/oneOcc, UniqueFibers", "#38bdf8"),
    ("R1", "S(n) Arithmetic & Capacity", "Two rules, Collision, Tally->BalInt->SnGauss->Q[i]", "#818cf8"),
    ("R2", "MSS-N & Obstruction Pressure", "4-gate obstP, Aleph/Agent, pool bounds, pricing", "#f59e0b"),
    ("R3", "Genesis Realization & Warrants", "5-step program, endorsement, cue/contact, 19L57G1", "#10b981"),
    ("R4", "Witnessed Difference (WDP / CODA)", "Co-boundary calculus, DDC, residual chains, 9-layer", "#06b6d4"),
    ("R5", "Local-to-Global Gluing (LGGR I-VI)", "zero periods, exact three-edge cochains, finite holonomy and LP duals", "#a855f7"),
    ("R6", "Cognitive Ops & Bell (COGOPS)", "Liar, Mind/Nash/Crowd, RSI no-go, Bell residuals", "#f97316"),
    ("R7", "Cosmos Ladder & AlephZero Kernel", "Quiescence floor, PartySheet flip, 6-stratum audit", "#ec4899"),
]

# Second numeric component of a reading address. Same buckets as cosmos_dag.
ALEPH_BRANCH_RUNG = {
    "0": "R0",
    "1": "R1",
    "2": "R4",
    "3": "R2",
    "4": "R5",
    "5": "R3",
    "6": "R6",
    "7": "R4",
    "8": "R7",
    "9": "R7",
}

LGGR_NAMED = {"LggrVIII", "WorldLGGRWitness"}
DECL_KINDS = (
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "opaque",
    "axiom",
    "inductive",
    "structure",
    "class",
    "instance",
)
MODIFIERS = ("private", "protected", "noncomputable", "unsafe", "partial", "meta")
def take_name(rest: str) -> str | None:
    """First declaration name, including Unicode Lean identifiers and dotted names."""
    if not rest or rest[0] in "([{:":
        return None
    if rest.startswith("«"):
        end = rest.find("»")
        if end < 0:
            return None
        return rest[: end + 1]
    index = 0
    while index < len(rest):
        ch = rest[index]
        if ch in " \t([{:":
            break
        if ch == ".":
            nxt = rest[index + 1] if index + 1 < len(rest) else ""
            if index == 0 or not nxt or nxt in " \t([{:":
                break
        index += 1
    name = rest[:index]
    return name or None
TOOLCHAIN_ROOTS = {"Init", "Lean", "Std"}


def blank_noncode(text: str) -> str:
    """Replace comments and string literals with spaces, keeping newlines.

    Interpolation holes (`s!"...{code}..."`) stay visible so a `sorry` inside
    a hole is still counted. Nested block comments are respected.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    comment_depth = 0
    string_mode: str | None = None
    hole_stack: list[int] = []

    def emit(ch: str, keep: bool = False) -> None:
        out.append(ch if keep or ch == "\n" else " ")

    while i < n:
        if comment_depth:
            if text.startswith("/-", i):
                comment_depth += 1
                emit("/")
                emit("-")
                i += 2
                continue
            if text.startswith("-/", i):
                comment_depth -= 1
                emit("-")
                emit("/")
                i += 2
                continue
            emit(text[i])
            i += 1
            continue
        if string_mode is not None:
            if text[i] == "\\" and i + 1 < n:
                emit(text[i])
                emit(text[i + 1])
                i += 2
                continue
            if string_mode == "interp" and text[i] == "{":
                emit("{", keep=True)
                hole_stack.append(1)
                string_mode = None
                i += 1
                continue
            if text[i] == '"':
                emit('"', keep=True)
                string_mode = None
                i += 1
                continue
            emit(text[i])
            i += 1
            continue
        if text.startswith("/-", i):
            comment_depth = 1
            emit("/")
            emit("-")
            i += 2
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                emit(text[i])
                i += 1
            continue
        if text[i] == '"':
            prev = text[i - 1] if i else ""
            nxt = text[i + 1] if i + 1 < n else ""
            if prev == "'" and nxt == "'":
                out.append(text[i])
                i += 1
                continue
            j = i - 1
            while j >= 0 and (text[j].isalnum() or text[j] == "_"):
                j -= 1
            interpolated = i >= 1 and text[i - 1] == "!" and j < i - 2
            string_mode = "interp" if interpolated else "plain"
            emit('"', keep=True)
            i += 1
            continue
        if hole_stack:
            if text[i] == "{":
                hole_stack[-1] += 1
                out.append("{")
                i += 1
                continue
            if text[i] == "}":
                hole_stack[-1] -= 1
                out.append("}")
                i += 1
                if hole_stack[-1] == 0:
                    hole_stack.pop()
                    string_mode = "interp"
                continue
        out.append(text[i])
        i += 1
    return "".join(out)


def header_imports(text: str) -> tuple[list[dict[str, str]], bool]:
    """Return header imports and whether the file opens with `prelude`.

    Same comment rules as `fm/lean/Aleph/check_import_boundary.py`: imports
    stop at the first non-import command.
    """
    depth = 0
    found: list[dict[str, str]] = []
    saw_prelude = False
    for line in text.splitlines():
        code: list[str] = []
        for token in re.split(r"(/-|-\/|--)", line):
            if token == "/-":
                depth += 1
            elif token == "-/" and depth:
                depth -= 1
            elif token == "--" and not depth:
                break
            elif not depth:
                code.append(token)
        stripped = "".join(code).strip().lstrip("\ufeff")
        if stripped in {"", "module"}:
            continue
        if stripped == "prelude":
            saw_prelude = True
            continue
        match = re.fullmatch(
            r"((?:(?:public|private|meta)\s+)*)import\s+(?:all\s+)?(.+)",
            stripped,
        )
        if not match:
            break
        modifiers = match.group(1).split()
        for name in match.group(2).split():
            found.append({"name": name, "modifiers": " ".join(modifiers)})
    return found, saw_prelude


def parse_declarations(blanked: str) -> list[dict[str, Any]]:
    declarations: list[dict[str, Any]] = []
    for line_no, line in enumerate(blanked.splitlines(), 1):
        parsed = _parse_decl_line(line)
        if parsed is not None:
            parsed["line"] = line_no
            declarations.append(parsed)
    return declarations


def _parse_decl_line(line: str) -> dict[str, Any] | None:
    s = line.strip()
    if not s:
        return None
    if s.startswith("@["):
        depth = 0
        index = 0
        while index < len(s):
            if s[index] == "[":
                depth += 1
            elif s[index] == "]":
                depth -= 1
                if depth == 0:
                    index += 1
                    break
            index += 1
        else:
            return None
        s = s[index:].strip()
        if not s:
            return None
    visibility = "public"
    progressed = True
    while progressed:
        progressed = False
        for modifier in MODIFIERS:
            if s.startswith(modifier + " ") or s.startswith(modifier + "\t"):
                if modifier == "private":
                    visibility = "private"
                s = s[len(modifier) :].strip()
                progressed = True
                break
    for kind in DECL_KINDS:
        if s == kind or s.startswith(kind + " ") or s.startswith(kind + "\t"):
            rest = s[len(kind) :].strip()
            name = take_name(rest) if rest else None
            if kind != "instance" and not name:
                return None
            recorded = "theorem" if kind == "lemma" else kind
            row: dict[str, Any] = {
                "kind": recorded,
                "name": name,
                "visibility": visibility,
            }
            if kind == "lemma":
                row["syntax"] = "lemma"
            return row
    return None


def module_parts(name: str) -> list[str]:
    parts: list[str] = []
    buf: list[str] = []
    i = 0
    while i < len(name):
        if name[i] == "«":
            if buf:
                parts.append("".join(buf))
                buf = []
            end = name.find("»", i + 1)
            if end < 0:
                raise ValueError(f"unclosed module quote in {name}")
            parts.append(name[i + 1 : end])
            i = end + 1
            if i < len(name):
                if name[i] != ".":
                    raise ValueError(f"expected '.' after quoted component in {name}")
                i += 1
        elif name[i] == ".":
            parts.append("".join(buf))
            buf = []
            i += 1
        else:
            buf.append(name[i])
            i += 1
    if buf:
        parts.append("".join(buf))
    if not parts or any(part == "" for part in parts):
        raise ValueError(f"empty module component in {name}")
    return parts


def module_id_from_path(path: Path) -> str:
    parts = list(path.relative_to(FM_LEAN).with_suffix("").parts)
    rendered: list[str] = []
    for part in parts:
        if part.isidentifier():
            rendered.append(part)
        else:
            rendered.append(f"«{part}»")
    return ".".join(rendered)


def path_from_module(name: str) -> Path:
    parts = module_parts(name)
    return FM_LEAN.joinpath(*parts[:-1], parts[-1] + ".lean")


def search_roots() -> list[Path]:
    """Package directories Lake uses as `srcDir`, plus the roots the import boundary checks."""
    roots = {
        Path("fm/lean/AnomalonCosmos"),
        Path("fm/lean/Math"),
        Path("fm/lean/ProofChecks"),
        Path("fm/lean"),
    }
    for config_rel in (Path("fm/lean/lakefile.toml"), Path("lakefile.toml")):
        config = REPO_ROOT / config_rel
        if not config.is_file():
            continue
        for library in tomllib.loads(config.read_text(encoding="utf-8")).get("lean_lib", []):
            src = Path(library.get("srcDir", "."))
            roots.add((config.parent / src).resolve().relative_to(REPO_ROOT))
    return sorted(roots, key=lambda item: item.as_posix())


def tracked_lean_files() -> set[str]:
    output = subprocess.check_output(
        ["git", "-C", str(REPO_ROOT), "ls-files", "-z", "--", "*.lean"],
        text=True,
    )
    return {path for path in output.split("\0") if path}


def resolve_import(name: str, tracked: set[str], roots: list[Path]) -> list[str]:
    parts = module_parts(name)
    suffix = Path(*parts[:-1], parts[-1] + ".lean")
    hits = []
    direct = path_from_module(name)
    if direct.is_file():
        hits.append(direct.relative_to(REPO_ROOT).as_posix())
    for root in roots:
        rel = (root / suffix).as_posix()
        if rel in tracked or (REPO_ROOT / rel).is_file():
            hits.append(rel)
    return sorted(set(hits))


def topological_check(node_ids: list[str], directed_edges: list[tuple[str, str]]) -> dict[str, Any]:
    adjacent: dict[str, list[str]] = {node: [] for node in node_ids}
    indegree: dict[str, int] = {node: 0 for node in node_ids}
    seen: set[tuple[str, str]] = set()
    for source, target in directed_edges:
        if source in adjacent and target in indegree and source != target and (source, target) not in seen:
            seen.add((source, target))
            adjacent[source].append(target)
            indegree[target] += 1
    queue = collections.deque([node for node, degree in indegree.items() if degree == 0])
    order: list[str] = []
    while queue:
        source = queue.popleft()
        order.append(source)
        for target in adjacent[source]:
            indegree[target] -= 1
            if indegree[target] == 0:
                queue.append(target)
    return {
        "acyclic": len(order) == len(node_ids),
        "node_count": len(node_ids),
        "visited_count": len(order),
        "cycle_nodes": sorted(node for node, degree in indegree.items() if degree > 0),
    }


def classify_module(path: Path) -> dict[str, str]:
    if path == AGGREGATE:
        return {
            "subgroup": "Aggregate",
            "rung": "AGG",
            "rung_rule": "fm/lean/Aleph.lean is the Lake root. It is not one rung.",
        }
    rel = path.relative_to(ALEPH_DIR)
    if rel.parts[0] == "Education":
        return {
            "subgroup": "Education",
            "rung": "R0",
            "rung_rule": "Education preface. Not given a reading-address branch.",
        }
    if len(rel.parts) != 1:
        parent = rel.parts[0]
        return {
            "subgroup": parent,
            "rung": "R0",
            "rung_rule": f"Lean file under Aleph/{parent}. No reading-address branch.",
        }
    stem = path.stem
    if "." not in stem:
        rung = "R5" if stem in LGGR_NAMED else "R0"
        return {
            "subgroup": "Named modules",
            "rung": rung,
            "rung_rule": (
                "Named root module. LggrVIII and WorldLGGRWitness use R5; "
                "every other named root module uses R0. Same display buckets as cosmos_dag."
            ),
        }
    address, _title = stem.rsplit(".", 1)
    components = address.split(".")
    if not all(component.isdigit() for component in components) or len(components) < 2:
        raise ValueError(f"reading address is not numeric: {path}")
    branch = components[1]
    if branch not in ALEPH_BRANCH_RUNG:
        raise ValueError(f"no rung for address branch {branch} in {path}")
    return {
        "subgroup": "Reading addresses",
        "rung": ALEPH_BRANCH_RUNG[branch],
        "rung_rule": (
            "Second component of the reading address, using the cosmos_dag "
            f"branch map. Address {address}, branch {branch}."
        ),
        "reading_address": address,
        "address_branch": branch,
    }


def prose_section_ids() -> dict[str, str]:
    text = AGGREGATE.read_text(encoding="utf-8")
    found: dict[str, str] = {}
    for stem, section in re.findall(r"Aleph\.«([^»]+)»`\s*\|\s*`(aleph:sec_[^`]+)`", text):
        found.setdefault(stem, section)
    return found


def lean_files() -> list[Path]:
    files = [
        AGGREGATE,
        *sorted(p for p in ALEPH_DIR.rglob("*.lean") if not p.is_relative_to(EXTERNAL_MATH)),
    ]
    return files


def scan_file(path: Path, prose: dict[str, str]) -> dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    blanked = blank_noncode(raw)
    imports, saw_prelude = header_imports(raw)
    declarations = parse_declarations(blanked)
    placement = classify_module(path)
    module_id = module_id_from_path(path)
    public_theorems = [
        row["name"]
        for row in declarations
        if row["kind"] == "theorem" and row["visibility"] == "public" and row["name"]
    ]
    norm = raw.replace("\r\n", "\n").strip().encode("utf-8")
    namespaces = sorted(set(re.findall(r"(?m)^[ \t]*namespace[ \t]+([A-Za-z0-9_.«»]+)", blanked)))
    print_axioms = re.findall(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+(\S+)", blanked)
    sorry_count = len(re.findall(r"\bsorry\b", blanked))
    ctor_admit = len(re.findall(r"(?m)^[ \t]*\|[ \t]*admit\b", blanked))
    tactic_admit = 0
    for line in blanked.splitlines():
        for match in re.finditer(r"\badmit\b", line):
            previous = line[: match.start()].rstrip()
            if previous.endswith("|") or previous.endswith("."):
                continue
            tactic_admit += 1
    counts = collections.Counter(row["kind"] for row in declarations)
    node: dict[str, Any] = {
        "id": module_id,
        "label": path.name,
        "stem": path.stem,
        "pillar": "Aleph",
        "subgroup": placement["subgroup"],
        "rung": placement["rung"],
        "rung_rule": placement["rung_rule"],
        "pkg_scope": "fm/lean",
        "lifecycle": "scaffold" if len(raw.splitlines()) <= 4 else "active",
        "norm_sha16": hashlib.sha256(norm).hexdigest()[:16],
        "path": path.relative_to(REPO_ROOT).as_posix(),
        "lines": len(raw.splitlines()),
        "theorem_count": counts["theorem"],
        "def_count": counts["def"],
        "abbrev_count": counts["abbrev"],
        "opaque_count": counts["opaque"],
        "structure_count": counts["structure"],
        "class_count": counts["class"],
        "inductive_count": counts["inductive"],
        "instance_count": counts["instance"],
        "example_count": len(re.findall(r"(?m)^[ \t]*(?:private[ \t]+)?example\b", blanked)),
        "custom_axiom_count": counts["axiom"],
        "print_axioms_count": len(print_axioms),
        "sorry_count": sorry_count + tactic_admit,
        "ctor_admit_count": ctor_admit,
        "uses_classical": bool(re.search(r"\bClassical\b", blanked)),
        "uses_mathlib": any(
            item["name"] == "Mathlib" or item["name"].startswith("Mathlib.") for item in imports
        ),
        "prelude": saw_prelude,
        "imports": [item["name"] for item in imports],
        "namespaces": namespaces,
        "sample_theorems": public_theorems[:6],
        "declarations": declarations,
        "in_aggregate_closure": False,
    }
    if "reading_address" in placement:
        node["reading_address"] = placement["reading_address"]
        node["address_branch"] = placement["address_branch"]
        node["section_id"] = f"aleph:sec_{placement['reading_address']}"
        prose_id = prose.get(path.stem)
        if prose_id:
            node["prose_section_id"] = prose_id
    return node


def build_dag() -> dict[str, Any]:
    prose = prose_section_ids()
    nodes = [scan_file(path, prose) for path in lean_files()]
    # Independent modules can share a printed reading address.
    counts = collections.Counter(n["section_id"] for n in nodes if "section_id" in n)
    for node in nodes:
        section = node.get("section_id")
        if section and counts[section] > 1:
            node["section_id"] = f"{section}:{node['id']}"
    by_id = {node["id"]: node for node in nodes}
    if len(by_id) != len(nodes):
        raise SystemExit("duplicate module ids")
    by_path = {node["path"]: node for node in nodes}

    tracked = tracked_lean_files()
    roots = search_roots()
    formal: list[dict[str, str]] = []
    external: list[dict[str, Any]] = []
    for node in nodes:
        for name in node["imports"]:
            hits = resolve_import(name, tracked, roots)
            aleph_hits = [hit for hit in hits if hit in by_path]
            if len(aleph_hits) > 1:
                raise SystemExit(f"import {name} matches several Aleph modules: {aleph_hits}")
            if len(aleph_hits) == 1:
                formal.append(
                    {
                        "from": by_path[aleph_hits[0]]["id"],
                        "to": node["id"],
                        "kind": "lean_import",
                        "import_name": name,
                    }
                )
                continue
            row: dict[str, Any] = {
                "from_external": name,
                "to": node["id"],
                "kind": "external_import",
                "import_name": name,
            }
            root_name = module_parts(name)[0]
            if root_name in TOOLCHAIN_ROOTS and not hits:
                row["toolchain"] = True
            elif hits:
                row["resolved_paths"] = hits
                if len(hits) == 1:
                    row["resolved_path"] = hits[0]
            else:
                row["unresolved"] = True
            external.append(row)

    section_by_module = {
        node["id"]: node["section_id"] for node in nodes if "section_id" in node
    }
    internal_section = [
        {
            "from": section_by_module[edge["from"]],
            "to": section_by_module[edge["to"]],
            "kind": "lean_import",
            "import_name": edge["import_name"],
        }
        for edge in formal
        if edge["from"] in section_by_module and edge["to"] in section_by_module
    ]

    dependencies: dict[str, set[str]] = collections.defaultdict(set)
    for edge in formal:
        dependencies[edge["to"]].add(edge["from"])
    closure: set[str] = set()
    pending = ["Aleph"]
    while pending:
        current = pending.pop()
        if current in closure:
            continue
        closure.add(current)
        pending.extend(sorted(dependencies[current] - closure))
    for node in nodes:
        node["in_aggregate_closure"] = node["id"] in closure

    sections = []
    for node in nodes:
        if "section_id" not in node:
            continue
        address, title = node["stem"].rsplit(".", 1)
        sections.append(
            {
                "id": node["section_id"],
                "module_id": node["id"],
                "section_no": address,
                "title": title,
                "file": node["path"],
                "line_start": 1,
                "line_end": node["lines"],
                "rung": node["rung"],
                "address_branch": node["address_branch"],
                "theorem_count": node["theorem_count"],
                "lines": node["lines"],
                "prose_section_id": node.get("prose_section_id"),
            }
        )

    sha_groups: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    stem_groups: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    theorem_files: dict[str, list[str]] = collections.defaultdict(list)
    for node in nodes:
        sha_groups[node["norm_sha16"]].append(node)
        stem_groups[node["stem"]].append(node)
        for row in node["declarations"]:
            if row["kind"] == "theorem" and row["visibility"] == "public" and row["name"]:
                theorem_files[row["name"]].append(node["path"])

    exact_duplicates = [
        {
            "norm_sha16": digest,
            "count": len(group),
            "lines": group[0]["lines"],
            "paths": [item["path"] for item in group],
        }
        for digest, group in sorted(sha_groups.items())
        if len(group) > 1
    ]
    drifted_forks = []
    for stem, group in sorted(stem_groups.items()):
        digests = {item["norm_sha16"] for item in group}
        if len(group) > 1 and len(digests) > 1:
            drifted_forks.append(
                {
                    "stem": stem,
                    "file_count": len(group),
                    "distinct_versions": len(digests),
                    "variants": [
                        {
                            "path": item["path"],
                            "norm_sha16": item["norm_sha16"],
                            "lines": item["lines"],
                            "thms": item["theorem_count"],
                            "lifecycle": item["lifecycle"],
                        }
                        for item in group
                    ],
                }
            )
    repeated = [
        {
            "theorem": name,
            "file_count": len(paths),
            "sample_paths": sorted(set(paths))[:6],
        }
        for name, paths in theorem_files.items()
        if len(paths) >= 3
    ]
    repeated.sort(key=lambda row: (-row["file_count"], row["theorem"]))

    file_topo = topological_check(
        [node["id"] for node in nodes],
        [(edge["from"], edge["to"]) for edge in formal],
    )
    section_topo = topological_check(
        [section["id"] for section in sections],
        [(edge["from"], edge["to"]) for edge in internal_section],
    )

    def tally(selected: list[dict[str, Any]]) -> dict[str, int]:
        return {
            "files": len(selected),
            "lines": sum(item["lines"] for item in selected),
            "theorems": sum(item["theorem_count"] for item in selected),
            "defs": sum(item["def_count"] for item in selected),
            "sorry": sum(item["sorry_count"] for item in selected),
            "custom_axioms": sum(item["custom_axiom_count"] for item in selected),
            "classical_files": sum(1 for item in selected if item["uses_classical"]),
            "mathlib_files": sum(1 for item in selected if item["uses_mathlib"]),
            "in_aggregate_closure": sum(1 for item in selected if item["in_aggregate_closure"]),
        }

    subgroup_stats = {
        name: tally([node for node in nodes if node["subgroup"] == name])
        for name in sorted({node["subgroup"] for node in nodes})
    }
    rung_matrix = []
    for rung_id, rung_name, focus, color in RUNGS:
        selected = [node for node in nodes if node["rung"] == rung_id]
        owned = [section for section in sections if section["rung"] == rung_id]
        rung_matrix.append(
            {
                "rung": rung_id,
                "name": rung_name,
                "focus": focus,
                "color": color,
                "files": len(selected),
                "theorems": sum(node["theorem_count"] for node in selected),
                "lines": sum(node["lines"] for node in selected),
                "sorry": sum(node["sorry_count"] for node in selected),
                "aleph_sections": [section["section_no"] for section in owned],
                "aleph_theorems": sum(section["theorem_count"] for section in owned),
            }
        )

    tree_children = []
    for rung_id, rung_name, _focus, _color in RUNGS:
        selected = [node for node in nodes if node["rung"] == rung_id]
        by_group: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
        for node in selected:
            by_group[node["subgroup"]].append(node)
        groups = []
        for group_name in sorted(by_group):
            leaves = []
            for node in by_group[group_name]:
                leaf = {
                    "name": node["label"],
                    "id": node["id"],
                    "lines": node["lines"],
                    "theorems": node["theorem_count"],
                    "lifecycle": node["lifecycle"],
                    "path": node["path"],
                }
                if "section_id" in node:
                    leaf["section_id"] = node["section_id"]
                leaves.append(leaf)
            groups.append({"name": f"{group_name} ({len(leaves)} files)", "children": leaves})
        tree_children.append({"name": f"{rung_id}: {rung_name}", "rung": rung_id, "children": groups})
    aggregate_nodes = [node for node in nodes if node["rung"] == "AGG"]
    if aggregate_nodes:
        tree_children.append(
            {
                "name": "Aggregate",
                "rung": "AGG",
                "children": [
                    {
                        "name": node["label"],
                        "id": node["id"],
                        "lines": node["lines"],
                        "theorems": node["theorem_count"],
                        "path": node["path"],
                    }
                    for node in aggregate_nodes
                ],
            }
        )

    summary = {
        "total_files": len(nodes),
        "total_lines": sum(node["lines"] for node in nodes),
        "total_theorems": sum(node["theorem_count"] for node in nodes),
        "total_defs": sum(node["def_count"] for node in nodes),
        "total_sorry": sum(node["sorry_count"] for node in nodes),
        "total_custom_axioms": sum(node["custom_axiom_count"] for node in nodes),
        "exact_duplicate_clusters": len(exact_duplicates),
        "exact_duplicate_files": sum(item["count"] for item in exact_duplicates),
        "drifted_stem_forks": len(drifted_forks),
        "classical_files_count": sum(1 for node in nodes if node["uses_classical"]),
        "mathlib_files_count": sum(1 for node in nodes if node["uses_mathlib"]),
        "formal_internal_import_edges": len(formal),
        "external_import_edges": len(external),
        "internal_section_edges": len(internal_section),
        "unresolved_imports": sum(1 for edge in external if edge.get("unresolved")),
        "toolchain_imports": sum(1 for edge in external if edge.get("toolchain")),
        "outside_aleph_file_imports": sum(1 for edge in external if edge.get("resolved_paths")),
        "ambiguous_external_imports": sum(
            1 for edge in external if len(edge.get("resolved_paths", [])) > 1
        ),
        "in_aggregate_closure": sum(1 for node in nodes if node["in_aggregate_closure"]),
        "outside_aggregate_closure": [
            node["path"] for node in nodes if not node["in_aggregate_closure"]
        ],
        "subgroups": subgroup_stats,
        "topological_checks": {
            "file_import_dag": file_topo,
            "aleph_section_dag": section_topo,
        },
    }

    formal.sort(key=lambda edge: (edge["to"], edge["from"], edge["import_name"]))
    external.sort(key=lambda edge: (edge["to"], edge["import_name"]))
    internal_section.sort(key=lambda edge: (edge["to"], edge["from"], edge["import_name"]))
    nodes.sort(key=lambda node: node["path"])
    sections.sort(key=lambda section: section["section_no"])

    return {
        "schema": "aleph_dag_v1",
        "derived_from": "anomalon_cosmos_dag_v2",
        "schema_notes": [
            "Nodes are the Lean modules fm/lean/Aleph.lean and fm/lean/Aleph/**/*.lean.",
            "formal_import edges run from the imported module to the importer.",
            "internal_section edges are the same imports restricted to reading-address modules, using ids aleph:sec_<address> with :<module_id> appended for shared addresses.",
            "external_import edges are header imports that do not resolve to an Aleph module. A file path is recorded when the module name matches a tracked Lean file under a Lake srcDir.",
            "There is no crosswalk_bridge edge. Those cosmos_dag links pointed at atlas, U0, and U1 paths that are not Aleph imports.",
            "Rungs are the cosmos_dag display buckets. A numbered module uses the second component of its reading address. They are not a separate proof of dependence.",
            "fm/lean/Aleph/_aleph_tree.json nests those flat filenames by address components. Each leaf rung uses this same second-component map.",
            "Declaration counts include private, protected, noncomputable, unsafe, partial, and meta. A lemma is counted as a theorem and marked syntax=lemma.",
            "uses_mathlib is true only when a header import is Mathlib or Mathlib.*. Comment mentions do not count.",
            "uses_classical is true when the comment-stripped source contains the identifier Classical.",
            "sorry_count counts the sorry keyword and an admit token that is not a constructor pattern. `| admit` and `.admit` in InertDiamond are the Ev.admit constructor, not a proof hole.",
            "in_aggregate_closure is the transitive import closure of the Lake root Aleph.",
            "prose_section_id, when present, is the aleph:sec_* label written in the comment table of fm/lean/Aleph.lean. It is not the section id.",
        ],
        "scope": {
            "roots": ["fm/lean/Aleph.lean", "fm/lean/Aleph"],
            "package": "fm/lean",
            "lake_target": "Aleph",
            "toolchain": "leanprover/lean4:v4.33.0",
        },
        "rungs": [{"id": rung, "name": name, "focus": focus, "color": color} for rung, name, focus, color in RUNGS],
        "summary": summary,
        "rung_matrix": rung_matrix,
        "audits": {
            "exact_duplicates": exact_duplicates,
            "drifted_forks": drifted_forks,
            "repeated_theorems": repeated,
            "classical_files": [node["path"] for node in nodes if node["uses_classical"]],
            "mathlib_files": [node["path"] for node in nodes if node["uses_mathlib"]],
            "sorry_files": [node["path"] for node in nodes if node["sorry_count"] > 0],
            "axiom_files": [node["path"] for node in nodes if node["custom_axiom_count"] > 0],
            "ctor_admit_files": [node["path"] for node in nodes if node["ctor_admit_count"] > 0],
            "unresolved_imports": [edge for edge in external if edge.get("unresolved")],
        },
        "tree": {
            "name": f"Aleph ({len(nodes)} Lean modules)",
            "children": tree_children,
        },
        "file_nodes": nodes,
        "aleph_sections": sections,
        "edges": {
            "formal_import": formal,
            "internal_section": internal_section,
            "external_import": external,
        },
    }


def validate(dag: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    files = lean_files()
    expected_paths = {path.relative_to(REPO_ROOT).as_posix() for path in files}
    nodes = dag["file_nodes"]
    got_paths = [node["path"] for node in nodes]
    if len(got_paths) != len(set(got_paths)):
        errors.append("duplicate node paths")
    if set(got_paths) != expected_paths:
        missing = sorted(expected_paths - set(got_paths))
        extra = sorted(set(got_paths) - expected_paths)
        errors.append(f"node paths differ from Aleph sources: missing={missing[:8]} extra={extra[:8]}")
    by_id = {}
    by_path = {}
    for node in nodes:
        path = REPO_ROOT / node["path"]
        if not path.is_file():
            errors.append(f"missing file {node['path']}")
            continue
        module_id = module_id_from_path(path)
        if node["id"] != module_id:
            errors.append(f"id {node['id']} != module {module_id}")
        if node["pillar"] != "Aleph":
            errors.append(f"{node['id']} pillar is not Aleph")
        by_id[node["id"]] = node
        by_path[node["path"]] = node
        raw = path.read_text(encoding="utf-8")
        imports, _prelude = header_imports(raw)
        import_names = [item["name"] for item in imports]
        if import_names != node["imports"]:
            errors.append(f"import list mismatch in {node['path']}")
        blanked = blank_noncode(raw)
        declarations = parse_declarations(blanked)
        if declarations != node["declarations"]:
            errors.append(f"declaration mismatch in {node['path']}")
        declared_lines = {row["line"] for row in declarations}
        for line_no, line in enumerate(blanked.splitlines(), 1):
            stripped = line.strip()
            if re.match(
                r"^(?:(?:private|protected|noncomputable|unsafe|partial|meta)\s+)*(theorem|lemma|def|abbrev|opaque|axiom|inductive|structure|class)\b",
                stripped,
            ) and line_no not in declared_lines:
                errors.append(f"declaration keyword not recorded: {node['path']}:{line_no}: {stripped[:120]}")
                break
        for row in node["declarations"]:
            if row["line"] < 1 or row["line"] > len(raw.splitlines()):
                errors.append(f"declaration line out of range in {node['path']}: {row}")
                break
            source_line = blanked.splitlines()[row["line"] - 1]
            parsed_line = _parse_decl_line(source_line)
            if parsed_line and parsed_line.get("name") and not str(parsed_line["name"]).startswith("«"):
                keyword = re.search(
                    r"\b(theorem|lemma|def|abbrev|opaque|axiom|inductive|structure|class|instance)\b",
                    source_line,
                )
                if keyword is not None:
                    after = source_line[keyword.end() :].lstrip()
                    name = str(parsed_line["name"])
                    if after.startswith(name):
                        nxt = after[len(name) : len(name) + 1]
                        if nxt and (nxt.isalnum() or nxt in "_'"):
                            errors.append(
                                f"declaration name looks truncated: {node['path']}:{row['line']} {name}"
                            )
                            break
            if row["kind"] == "theorem":
                if not re.search(r"\b(theorem|lemma)\b", source_line):
                    errors.append(f"theorem line does not declare a theorem: {node['path']}:{row['line']}")
                    break
            elif row["name"] and row["name"] not in source_line and row["name"].strip("«»") not in source_line:
                errors.append(f"declaration name absent on its line: {node['path']}:{row['line']} {row['name']}")
                break

    formal = dag["edges"]["formal_import"]
    external = dag["edges"]["external_import"]
    incoming: dict[str, list[str]] = collections.defaultdict(list)
    for edge in formal:
        if edge["from"] not in by_id or edge["to"] not in by_id:
            errors.append(f"formal edge leaves the node set: {edge}")
            continue
        if edge["kind"] != "lean_import":
            errors.append(f"formal edge kind: {edge}")
        target = path_from_module(edge["import_name"])
        expected = by_id[edge["from"]]["path"]
        actual = target.relative_to(REPO_ROOT).as_posix()
        if actual != expected:
            errors.append(f"import {edge['import_name']} resolves to {actual}, edge says {expected}")
        if edge["import_name"] not in by_id[edge["to"]]["imports"]:
            errors.append(f"{edge['to']} has no import {edge['import_name']}")
        incoming[edge["to"]].append(edge["import_name"])
    for edge in external:
        if edge["to"] not in by_id:
            errors.append(f"external edge target missing: {edge}")
            continue
        if edge["import_name"] not in by_id[edge["to"]]["imports"]:
            errors.append(f"external import not in header: {edge}")
        for resolved in edge.get("resolved_paths", []):
            if not (REPO_ROOT / resolved).is_file():
                errors.append(f"resolved external import missing: {resolved}")
        if edge.get("toolchain") and edge.get("resolved_paths"):
            errors.append(f"toolchain import also names a file: {edge}")
        direct = path_from_module(edge["import_name"]).relative_to(REPO_ROOT).as_posix()
        if direct in by_path:
            errors.append(f"external edge points at an Aleph module: {edge}")
        incoming[edge["to"]].append(edge["import_name"])
    for node in nodes:
        if sorted(incoming[node["id"]]) != sorted(node["imports"]):
            errors.append(f"edges do not cover imports of {node['path']}")

    file_topo = topological_check(
        [node["id"] for node in nodes],
        [(edge["from"], edge["to"]) for edge in formal],
    )
    if not file_topo["acyclic"]:
        errors.append(f"file import graph has a cycle: {file_topo['cycle_nodes'][:12]}")
    stored = dag["summary"]["topological_checks"]["file_import_dag"]
    if stored.get("acyclic") is not True or stored.get("node_count") != len(nodes):
        errors.append("stored file topological check does not match")
    section_ids = [section["id"] for section in dag["aleph_sections"]]
    if len(section_ids) != len(set(section_ids)):
        errors.append("duplicate section ids")
    section_edges = dag["edges"]["internal_section"]
    section_topo = topological_check(
        section_ids,
        [(edge["from"], edge["to"]) for edge in section_edges],
    )
    if not section_topo["acyclic"]:
        errors.append(f"section graph has a cycle: {section_topo['cycle_nodes'][:12]}")
    if any(edge["from"] == edge["to"] for edge in formal):
        errors.append("self-import")
    return errors


def inventory_blockers(summary: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    if summary["mathlib_files_count"]:
        errors.append(f"Mathlib imports present ({summary['mathlib_files_count']})")
    if summary["unresolved_imports"]:
        errors.append(f"unresolved imports present ({summary['unresolved_imports']})")
    if summary["total_sorry"]:
        errors.append(f"sorry present ({summary['total_sorry']})")
    if summary["total_custom_axioms"]:
        errors.append(f"custom axioms present ({summary['total_custom_axioms']})")
    return errors


def self_test_inventory() -> None:
    clean = {
        "mathlib_files_count": 0,
        "unresolved_imports": 0,
        "total_sorry": 0,
        "total_custom_axioms": 0,
    }
    unresolved = dict(clean, unresolved_imports=1)
    sorry = dict(clean, total_sorry=1)
    mathlib = dict(clean, mathlib_files_count=1)
    axioms = dict(clean, total_custom_axioms=1)
    if inventory_blockers(clean):
        raise SystemExit("clean summary was rejected")
    if not inventory_blockers(unresolved) or not inventory_blockers(sorry):
        raise SystemExit("unresolved import or sorry was accepted")
    if not inventory_blockers(mathlib) or not inventory_blockers(axioms):
        raise SystemExit("mathlib import or custom axiom was accepted")


def reading_address_key(stem: str) -> tuple[int, ...] | None:
    """Numeric components of a flat `<address>.<Stem>` module, or None."""
    if "." not in stem:
        return None
    address, _title = stem.rsplit(".", 1)
    components = address.split(".")
    if len(components) < 2 or not all(component.isdigit() for component in components):
        return None
    return tuple(int(component) for component in components)


def address_text(key: tuple[int, ...]) -> str:
    return ".".join(str(part) for part in key)


def address_tree_document() -> dict[str, Any]:
    """Nest flat Aleph filenames by the address written in the filename."""
    entries: list[tuple[tuple[int, ...], str, str]] = []
    named: list[str] = []
    for path in ALEPH_DIR.glob("*.lean"):
        posix = path.relative_to(REPO_ROOT).as_posix()
        key = reading_address_key(path.stem)
        if key is None:
            named.append(posix)
            continue
        address, title = path.stem.rsplit(".", 1)
        if address_text(key) != address or posix != f"fm/lean/Aleph/{address}.{title}.lean":
            raise SystemExit(f"filename prefix is not its tree path: {posix}")
        entries.append((key, title, posix))
    entries.sort()
    named.sort()
    leaves: dict[tuple[int, ...], list[str]] = {}
    tree: dict[str, Any] = {}
    for key, title, posix in entries:
        node = tree
        components = [str(part) for part in key]
        for component in components[:-1]:
            slot = node.setdefault(component, {})
            if "files" in slot:
                raise SystemExit(f"{address_text(key)} extends a leaf address")
            node = slot.setdefault("children", {})
        last = components[-1]
        slot = node.setdefault(
            last,
            {"address": address_text(key), "rung": ALEPH_BRANCH_RUNG[str(key[1])], "files": []},
        )
        if "files" not in slot:
            raise SystemExit(f"{address_text(key)} collides with an internal address node")
        slot["files"].append({"stem": title, "file": posix})
        leaves.setdefault(key, []).append(posix)
    return {
        "schema": "aleph_address_tree_v1",
        "root": "fm/lean/Aleph",
        "notes": [
            "Flat files fm/lean/Aleph/<address>.<Stem>.lean are nested by the numeric components of <address>.",
            "The filename prefix is the path of keys from this tree to that leaf. Files that share an address are listed together on that leaf.",
            "The second address component selects the display rung recorded on each leaf.",
            "Named root modules have no numeric address and are listed separately.",
        ],
        "rung_by_second_component": dict(ALEPH_BRANCH_RUNG),
        "counts": {
            "address_files": sum(len(paths) for paths in leaves.values()),
            "address_nodes": len(leaves),
            "shared_addresses": sum(1 for paths in leaves.values() if len(paths) > 1),
            "named_root_modules": len(named),
        },
        "tree": tree,
        "named_root_modules": named,
    }


def render_address_tree() -> str:
    return json.dumps(address_tree_document(), indent=2, ensure_ascii=False) + "\n"


_IMPORT_LINE = re.compile(r"^import Aleph\.«([^»]+)»$")


def owner_import_place_errors(aggregate_text: str, owner_stems: list[str]) -> list[str]:
    """Each Discovery owner import sits after the greatest smaller reading address."""
    numbered: list[tuple[int, tuple[int, ...]]] = []
    for index, line in enumerate(aggregate_text.splitlines()):
        match = _IMPORT_LINE.fullmatch(line)
        if not match:
            continue
        key = reading_address_key(match.group(1))
        if key is not None:
            numbered.append((index, key))
    by_key = {key: index for index, key in numbered}
    if len(by_key) != len(numbered):
        return ["duplicate reading-address import in fm/lean/Aleph.lean"]
    owners: list[tuple[int, ...]] = []
    errors: list[str] = []
    for stem in owner_stems:
        key = reading_address_key(stem)
        if key is None or key not in by_key:
            errors.append(f"missing aggregate import for {stem}")
            continue
        owners.append(key)
    if errors:
        return errors
    owner_set = set(owners)
    for key in owners:
        smaller = [item for _, item in numbered if item < key]
        if not smaller:
            errors.append(f"no smaller address than {address_text(key)}")
            continue
        predecessor = max(smaller)
        if by_key[key] < by_key[predecessor]:
            errors.append(
                f"{address_text(key)} is imported before {address_text(predecessor)}"
            )
            continue
        between = [item for index, item in numbered if by_key[predecessor] < index < by_key[key]]
        expected = sorted(item for item in owner_set if predecessor < item < key)
        if between != expected:
            errors.append(
                f"imports between {address_text(predecessor)} and {address_text(key)} "
                f"are {[address_text(item) for item in between]}"
            )
    return errors


def main() -> None:
    if "--self-test" in sys.argv:
        self_test_inventory()
        print("DAG_SELF_TEST_PASS")
        return
    dag = build_dag()
    errors = validate(dag)
    if errors:
        for error in errors[:40]:
            print(error, file=sys.stderr)
        raise SystemExit(f"{len(errors)} validation errors")
    payload = json.dumps(dag, indent=2, ensure_ascii=False) + "\n"
    tree_payload = render_address_tree()
    check_only = "--check" in sys.argv
    if check_only:
        current = OUT_PATH.read_text(encoding="utf-8")
        if current != payload:
            raise SystemExit("aleph_dag.json does not match a fresh scan")
        if not ADDRESS_TREE_PATH.is_file() or ADDRESS_TREE_PATH.read_text(encoding="utf-8") != tree_payload:
            raise SystemExit("_aleph_tree.json does not match the Aleph filenames")
        print("aleph_dag.json matches the Aleph sources")
        print("_aleph_tree.json matches the Aleph filenames")
    else:
        OUT_PATH.write_text(payload, encoding="utf-8", newline="\n")
        ADDRESS_TREE_PATH.write_text(tree_payload, encoding="utf-8", newline="\n")
        reloaded = json.loads(OUT_PATH.read_text(encoding="utf-8"))
        if reloaded["schema"] != "aleph_dag_v1":
            raise SystemExit("written JSON did not reload")
        if json.loads(tree_payload)["schema"] != "aleph_address_tree_v1":
            raise SystemExit("address tree did not reload")
    summary = dag["summary"]
    topo = summary["topological_checks"]
    print(
        f"files={summary['total_files']} theorems={summary['total_theorems']} "
        f"defs={summary['total_defs']} formal_edges={summary['formal_internal_import_edges']} "
        f"external_edges={summary['external_import_edges']} "
        f"section_edges={summary['internal_section_edges']} "
        f"sections={len(dag['aleph_sections'])}"
    )
    print(
        f"acyclic_files={topo['file_import_dag']['acyclic']} "
        f"acyclic_sections={topo['aleph_section_dag']['acyclic']} "
        f"mathlib={summary['mathlib_files_count']} sorry={summary['total_sorry']} "
        f"axioms={summary['total_custom_axioms']} unresolved={summary['unresolved_imports']}"
    )
    print(f"aggregate_closure={summary['in_aggregate_closure']} outside={summary['outside_aggregate_closure']}")
    for edge in dag["audits"]["unresolved_imports"]:
        print(f"unresolved {edge['to']} {edge['import_name']}")
    for path in dag["audits"]["mathlib_files"]:
        print(f"mathlib {path}")
    blocked = inventory_blockers(summary)
    if blocked:
        for item in blocked:
            print(item, file=sys.stderr)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
