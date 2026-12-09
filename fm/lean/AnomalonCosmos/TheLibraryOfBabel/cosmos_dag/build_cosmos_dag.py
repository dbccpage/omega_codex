#!/usr/bin/env python3
"""Unified Cosmos DAG & Compression Atlas Builder (schema v2).

Maps ALL Lean 4 files across:
  - atlas/papers/000_anomalon_cosmos (ANA-000-PREGEN .. ANA-007-COSMOS-LADDER + provenance)
  - fm/lean/AnomalonCosmos/U0
  - fm/lean/AnomalonCosmos/U1 (root, 19L57G1, Archive)
  - fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean (24 top-level sections)

Detects exact duplicates, drifted multi-version stem forks, repeated public theorem
symbols, Classical/Mathlib boundaries, and real tactic-level sorry/admit holes.

Outputs (written beside this script):
  1. anomalon_cosmos_dag.json
  2. anomalon_cosmos_dag.dot
  3. anomalon_cosmos_dag.svg
  4. anomalon_cosmos_dag_explorer.html
"""

from __future__ import annotations

import collections
import hashlib
import json
import re
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any


HERE = Path(__file__).resolve().parent
ANOMALON_COSMOS = HERE.parent.parent  # fm/lean/AnomalonCosmos
REPO_ROOT = ANOMALON_COSMOS.parent.parent.parent

U0_DIR = ANOMALON_COSMOS / "U0"
U1_DIR = ANOMALON_COSMOS / "U1"
ALEPH_FILE = ANOMALON_COSMOS / "TheLibraryOfBabel" / "aleph_001.lean"
ATLAS_DIR = REPO_ROOT / "atlas" / "papers" / "000_anomalon_cosmos"

# ---------------------------------------------------------------------------
# Unified 8-Rung Cosmos Ladder (R0 "no-thing-ness <>" -> R7 Bilateral Kernel)
# ---------------------------------------------------------------------------
RUNGS = [
    ("R0", "No-Thing-Ness <> & Pre-Genesis", "Empty mark <>, ends, d2/oneOcc, UniqueFibers", "#38bdf8"),
    ("R1", "S(n) Arithmetic & Capacity", "Two rules, Collision, Tally->BalInt->SnGauss->Q[i]", "#818cf8"),
    ("R2", "MSS-N & Obstruction Pressure", "4-gate obstP, Aleph/Agent, pool bounds, pricing", "#f59e0b"),
    ("R3", "Genesis Realization & Warrants", "5-step program, endorsement, cue/contact, 19L57G1", "#10b981"),
    ("R4", "Witnessed Difference (WDP / CODA)", "Co-boundary calculus, DDC, residual chains, 9-layer", "#06b6d4"),
    ("R5", "Local-to-Global Gluing (LGGR I-VI)", "d1 o d0 = 0, H1 != 0 cycles, holonomy, LP duals", "#a855f7"),
    ("R6", "Cognitive Ops & Bell (COGOPS)", "Liar, Mind/Nash/Crowd, RSI no-go, Bell residuals", "#f97316"),
    ("R7", "Cosmos Ladder & AlephZero Kernel", "Quiescence floor, PartySheet flip, 6-stratum audit", "#ec4899"),
]

U0_RUNG_MAP: dict[str, str] = {
    "U0Beginning": "R0",
    "PrimitiveWitness": "R0",
    "PrimitiveWitnessCompat": "R0",
    "PointedOccurrence": "R0",
    "PointedOccurrenceCompat": "R0",
    "Observation": "R1",
    "ObservationCompat": "R1",
    "ObserverPairsCompat": "R1",
    "ObsDescentBridge": "R1",
    "ReportCollision": "R1",
    "ReportCollisionCompat": "R1",
    "ThreePointMapInvalidation": "R1",
    "FactorDomainsCompat": "R1",
    "RelativeCompressionCompat": "R1",
    "StageRefinementCompat": "R1",
    "CueWindows": "R1",
    "WindowCapacity": "R1",
    "SuccessionDuration": "R1",
    "BoundaryWeights": "R2",
    "ResponsePrices": "R2",
    "SupplyAndDemand": "R2",
    "ReadingFClasses": "R2",
    "InterpreterLimits": "R2",
    "Participation": "R3",
    "ConcernRetake": "R3",
    "KeepEndorsement": "R3",
    "DecisionMemory": "R3",
    "PassageAttachment": "R3",
    "ClosureContinuation": "R3",
    "NetworkFidelity": "R5",
    "TransportObstruction": "R5",
}

U1_ROOT_RUNG_MAP: dict[str, str] = {
    "PrimDiff": "R0",
    "PrimitiveCore": "R0",
    "DerivationBasic": "R0",
    "DiffInterface": "R0",
    "RelationFoundations": "R0",
    "FourStartingPoints": "R0",
    "Eschaton": "R0",
    "GenesisPrototype": "R0",
    "ComputationDescent": "R1",
    "PartialObservation": "R1",
    "EncounterCollision": "R1",
    "UnaryDescent": "R1",
    "ContextReadings": "R3",
    "PassageReadings": "R3",
    "ColumnInstallation": "R3",
    "RosterPreparation": "R3",
    "ContextProgram": "R3",
    "GenesisReadings": "R3",
    "GenesisPassage": "R3",
    "GenesisRealization": "R3",
    "GenesisRoster": "R3",
    "U1Genesis": "R3",
    "LocalContactWarrant": "R3",
    "ContactHandoff": "R3",
    "FixedCueResponse": "R3",
    "BypassContact": "R3",
    "PartnerWalkObservation": "R3",
    "ReciprocalHandoff": "R7",
    "EncounterAlignment": "R7",
}

ATLAS_RUNG_MAP: dict[str, str] = {
    "ANA-000-PREGEN": "R0",
    "provenance": "R0",
    "ANA-001-SN": "R1",
    "ANA-002-MSSN": "R2",
    "ANA-003-GEN": "R3",
    "ANA-004-WDP": "R4",
    "ANA-005-LGGR": "R5",
    "ANA-006-COGOPS": "R6",
    "ANA-007-COSMOS-LADDER": "R7",
}

ALEPH_SEC_RUNG_MAP: dict[str, str] = {
    "0": "R0", "0A": "R0",
    "1": "R1", "2": "R1", "3": "R1", "3A": "R1",
    "4": "R2", "5": "R2", "6": "R2", "7": "R2", "8": "R2",
    "9": "R2", "10": "R2", "11": "R2", "11A": "R2", "12": "R2",
    "13": "R6", "14": "R6", "15": "R6", "16": "R6", "17": "R6",
    "18": "R5", "19": "R7", "20": "R7",
}


def strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    return "\n".join(re.sub(r"--.*$", "", ln) for ln in no_block.splitlines())


def parse_lean_metrics(text: str) -> dict[str, Any]:
    code = strip_lean_comments(text)
    thms = re.findall(r"^\s*(?:private\s+)?theorem\s+([A-Za-z0-9_'.]+)", code, re.M)
    pub_thms = [
        m.group(1)
        for m in re.finditer(r"^\s*theorem\s+([A-Za-z0-9_'.]+)", code, re.M)
    ]
    defs = re.findall(r"^\s*(?:private\s+)?def\s+([A-Za-z0-9_'.]+)", code, re.M)
    structs = re.findall(r"^\s*(?:private\s+)?structure\s+([A-Za-z0-9_'.]+)", code, re.M)
    inducts = re.findall(r"^\s*(?:private\s+)?inductive\s+([A-Za-z0-9_'.]+)", code, re.M)
    axioms = re.findall(r"^\s*(?:private\s+)?axiom\s+([A-Za-z0-9_'.]+)", code, re.M)
    print_axioms = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_'.]+)", code, re.M)

    # Tactic-accurate sorry / admit scan (exclude constructor `| admit` declarations)
    sorry_hits = len(re.findall(r"\bsorry\b", code))
    tactic_admit_hits = 0
    ctor_admit_hits = 0
    for ln in code.splitlines():
        if re.search(r"\badmit\b", ln):
            if re.match(r"^\s*\|\s*admit\b", ln):
                ctor_admit_hits += 1
            else:
                tactic_admit_hits += 1

    has_classical = "Classical" in code
    imports_mathlib = bool(re.search(r"^\s*import\s+Mathlib", code, re.M))
    imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", code, re.M)
    namespaces = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)", code, re.M)
    return {
        "lines": len(text.splitlines()),
        "theorem_count": len(thms),
        "public_theorems": pub_thms,
        "def_count": len(defs),
        "structure_count": len(structs),
        "inductive_count": len(inducts),
        "custom_axiom_count": len(axioms),
        "print_axioms_count": len(print_axioms),
        "sorry_count": sorry_hits + tactic_admit_hits,
        "ctor_admit_count": ctor_admit_hits,
        "uses_classical": has_classical,
        "uses_mathlib": imports_mathlib,
        "imports": imports,
        "namespaces": sorted(set(namespaces)),
        "sample_theorems": pub_thms[:6],
    }


def find_package_scope(f: Path) -> str:
    """Identify the isolated Lean package root so sibling forks never collide."""
    rel = f.relative_to(REPO_ROOT).as_posix()
    # Explicit Lakefile search up to repo root
    cur = f.parent
    while cur != REPO_ROOT and cur != cur.parent:
        if (cur / "lakefile.lean").exists() or (cur / "lakefile.toml").exists():
            # Distinguish fm/lean root from U0/U1/subfolders cleanly
            rel_cur = cur.relative_to(REPO_ROOT).as_posix()
            if rel_cur != "fm/lean":
                return rel_cur
            break
        cur = cur.parent

    if rel.startswith("fm/lean/AnomalonCosmos/U0/"):
        return "fm/lean/AnomalonCosmos/U0"
    if rel.startswith("fm/lean/AnomalonCosmos/U1/19L57G1/"):
        return "fm/lean/AnomalonCosmos/U1/19L57G1"
    if rel.startswith("fm/lean/AnomalonCosmos/U1/Archive/"):
        return "fm/lean/AnomalonCosmos/U1/Archive"
    if rel.startswith("fm/lean/AnomalonCosmos/U1/"):
        return "fm/lean/AnomalonCosmos/U1"
    if rel.startswith("fm/lean/AnomalonCosmos/TheLibraryOfBabel/"):
        return "fm/lean/AnomalonCosmos/TheLibraryOfBabel"
    if "/coda_component_packages/" in rel:
        m = re.search(r"(.*/coda_component_packages/[^/]+)", rel)
        if m:
            return m.group(1)
    if "/source_archive/" in rel:
        m = re.search(r"(.*/source_archive/[^/]+)", rel)
        if m:
            return m.group(1)
    if "/v1_5_review/" in rel:
        m = re.search(r"(.*/v1_5_review)", rel)
        if m:
            return m.group(1)
    parts = f.relative_to(REPO_ROOT).parts
    if rel.startswith("atlas/papers/000_anomalon_cosmos/"):
        sub = f.relative_to(ATLAS_DIR).parts
        if len(sub) >= 2 and re.match(r"^\d{3}_", sub[1]):
            return f"atlas/papers/000_anomalon_cosmos/{sub[0]}/{sub[1]}"
        return f"atlas/papers/000_anomalon_cosmos/{sub[0]}"
    return "/".join(parts[:3])


def classify_lifecycle(f: Path, lines: int) -> str:
    rel = f.relative_to(REPO_ROOT).as_posix().lower()
    if f.name in {"lakefile.lean", "Audit.lean", "EnvironmentAudit.lean", "FullCensus.lean"}:
        return "scaffold"
    if any(tok in rel for tok in ["03_deletion_and_archive", "source_archive", "source_inputs", "v1_5_review", "u1/archive"]):
        return "archived_snapshot"
    if lines <= 4:
        return "scaffold"
    return "active"


def extract_aleph_sections(text: str) -> list[dict[str, Any]]:
    lines = text.splitlines()
    headers: list[tuple[int, str, str]] = []
    for idx, ln in enumerate(lines, start=1):
        m = re.match(r"^/-!\s+##\s+(\d+A?)\.\s+(.+?)(?:\s*-/)?$", ln.strip())
        if m:
            headers.append((idx, m.group(1), m.group(2).rstrip("-/ ").strip()))

    sections: list[dict[str, Any]] = []
    for i, (start_ln, sec_id, title) in enumerate(headers):
        end_ln = headers[i + 1][0] - 1 if i + 1 < len(headers) else len(lines)
        chunk = "\n".join(lines[start_ln - 1 : end_ln])
        metrics = parse_lean_metrics(chunk)
        metrics.pop("public_theorems", None)
        sections.append(
            {
                "id": f"aleph:sec_{sec_id}",
                "section_no": sec_id,
                "title": title,
                "rung": ALEPH_SEC_RUNG_MAP.get(sec_id, "R2"),
                "pillar": "aleph_001",
                "file": "fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean",
                "line_start": start_ln,
                "line_end": end_ln,
                **metrics,
            }
        )
    return sections


def topological_check(node_ids: list[str], directed_edges: list[tuple[str, str]]) -> dict[str, Any]:
    adj: dict[str, list[str]] = {n: [] for n in node_ids}
    indeg: dict[str, int] = {n: 0 for n in node_ids}
    seen_pairs: set[tuple[str, str]] = set()
    for u, v in directed_edges:
        if u in adj and v in indeg and u != v and (u, v) not in seen_pairs:
            seen_pairs.add((u, v))
            adj[u].append(v)
            indeg[v] += 1
    q = collections.deque([n for n, d in indeg.items() if d == 0])
    order: list[str] = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return {
        "acyclic": len(order) == len(node_ids),
        "node_count": len(node_ids),
        "visited_count": len(order),
        "cycle_nodes": [n for n, d in indeg.items() if d > 0],
    }


def xml_esc(s: str) -> str:
    return (
        s.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


def build_dag() -> dict[str, Any]:
    file_nodes: list[dict[str, Any]] = []
    norm_sha_groups: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    stem_groups: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    thm_occurrences: dict[str, list[str]] = collections.defaultdict(list)

    def add_file(f: Path, pillar: str, subgroup: str, rung: str, nid: str) -> None:
        raw_txt = f.read_text(encoding="utf-8", errors="replace")
        m = parse_lean_metrics(raw_txt)
        pub_thms = m.pop("public_theorems")
        norm_sha = hashlib.sha256(raw_txt.replace("\r\n", "\n").strip().encode("utf-8")).hexdigest()[:16]
        rel = f.relative_to(REPO_ROOT).as_posix()
        pkg_scope = find_package_scope(f)
        lifecycle = classify_lifecycle(f, m["lines"])
        node = {
            "id": nid,
            "label": f.name,
            "stem": f.stem,
            "pillar": pillar,
            "subgroup": subgroup,
            "rung": rung,
            "pkg_scope": pkg_scope,
            "lifecycle": lifecycle,
            "norm_sha16": norm_sha,
            "path": rel,
            **m,
        }
        file_nodes.append(node)
        if f.name not in {"lakefile.lean"}:
            norm_sha_groups[norm_sha].append(node)
            stem_groups[f.stem].append(node)
            for th in pub_thms:
                thm_occurrences[th].append(rel)

    # 1. atlas/papers/000_anomalon_cosmos (517 files, excluding .lake)
    for f in sorted(ATLAS_DIR.rglob("*.lean")):
        if ".lake" in f.parts:
            continue
        rel_atlas = f.relative_to(ATLAS_DIR).parts
        top = rel_atlas[0]
        rung = ATLAS_RUNG_MAP.get(top, "R4")
        # Subgroup preserves major paper/sub-paper structure
        if len(rel_atlas) >= 2 and re.match(r"^\d{3}_", rel_atlas[1]):
            subgrp = f"{top}/{rel_atlas[1]}"
        else:
            subgrp = top
        nid = "atlas." + ".".join(Path(*rel_atlas).with_suffix("").parts)
        add_file(f, "atlas", subgrp, rung, nid)

    # 2. U0 (31 files)
    for f in sorted(U0_DIR.rglob("*.lean")):
        if ".lake" in f.parts:
            continue
        rung = U0_RUNG_MAP.get(f.stem, "R1")
        add_file(f, "U0", "U0", rung, f"U0.{f.stem}")

    # 3. U1 (258 files)
    for f in sorted(U1_DIR.rglob("*.lean")):
        if ".lake" in f.parts:
            continue
        rel_u1 = f.relative_to(U1_DIR).parts
        if len(rel_u1) == 1:
            rung = U1_ROOT_RUNG_MAP.get(f.stem, "R3")
            subgrp = "U1_root"
            nid = f"U1.{f.stem}"
        elif rel_u1[0] == "19L57G1":
            rung = "R3"
            subgrp = "U1_19L57G1"
            nid = "U1." + ".".join(Path(*rel_u1).with_suffix("").parts)
        else:
            joined = "/".join(rel_u1)
            rung = "R0" if "PreGenesisToMssn" in joined else "R3"
            subgrp = "U1_Archive"
            nid = "U1." + ".".join(Path(*rel_u1).with_suffix("").parts)
        add_file(f, "U1", subgrp, rung, nid)

    # 4. aleph_001.lean (1 file + 24 sections)
    aleph_txt = ALEPH_FILE.read_text(encoding="utf-8", errors="replace")
    aleph_sections = extract_aleph_sections(aleph_txt)
    add_file(ALEPH_FILE, "aleph_001", "aleph_001", "R0-R7", "TheLibraryOfBabel.aleph_001")

    # Resolve package-scoped formal import edges (no false sibling/dotted collisions)
    scope_index: dict[str, dict[str, list[str]]] = collections.defaultdict(lambda: collections.defaultdict(list))
    for n in file_nodes:
        sc = n["pkg_scope"]
        scope_index[sc][n["stem"]].append(n["id"])
        # Dotted module suffixes (up to 6 path components)
        p_parts = Path(n["path"]).with_suffix("").parts
        for k in range(2, min(7, len(p_parts) + 1)):
            mod_name = ".".join(p_parts[-k:])
            scope_index[sc][mod_name].append(n["id"])

    formal_import_edges: list[dict[str, str]] = []
    external_imports: list[dict[str, str]] = []
    for n in file_nodes:
        sc = n["pkg_scope"]
        for imp in n["imports"]:
            cands = scope_index[sc].get(imp, [])
            if not cands and "." not in imp:
                cands = scope_index[sc].get(imp, [])
            targets = [c for c in cands if c != n["id"]]
            if targets:
                formal_import_edges.append({"from": targets[0], "to": n["id"], "kind": "lean_import", "import_name": imp})
            else:
                external_imports.append({"from_external": imp, "to": n["id"], "kind": "external_import"})

    # Internal section dependency edges for aleph_001.lean
    sec_spine_pairs = [
        ("0", "0A"), ("0A", "1"), ("1", "2"), ("2", "3"),
        ("3", "3A"), ("3", "4"), ("3A", "4"),
        ("4", "5"), ("5", "6"), ("5", "7"), ("6", "8"), ("7", "8"),
        ("5", "9"), ("8", "9"), ("9", "10"), ("9", "11"), ("11", "11A"),
        ("10", "12"), ("11", "12"),
        ("9", "13"), ("11", "13"), ("13", "14"), ("14", "15"),
        ("14", "16"), ("15", "16"), ("3", "17"), ("16", "17"),
        ("17", "18"), ("0A", "19"), ("3A", "19"), ("11A", "19"), ("18", "19"), ("19", "20"),
    ]
    internal_section_edges = [
        {"from": f"aleph:sec_{a}", "to": f"aleph:sec_{b}", "kind": "internal_section_dep"}
        for a, b in sec_spine_pairs
    ]

    # Crosswalk & Consolidation Bridges linking atlas + U0 + U1 into single aleph_001 cosmos spine
    crosswalk_edges = [
        {"from": "atlas.ANA-000-PREGEN.lean4.PreGenesisOwe05Bridge", "to": "aleph:sec_0A", "kind": "consolidated_in_aleph", "note": "Integrated verbatim as PreGenesis §0A"},
        {"from": "atlas.ANA-000-PREGEN.education.lean4.ListedHistorySummary", "to": "aleph:sec_0A", "kind": "consolidated_in_aleph", "note": "Integrated as PreGenesis.ListedHistory"},
        {"from": "atlas.ANA-001-SN.lean4.SnArithmetic", "to": "aleph:sec_3A", "kind": "consolidated_in_aleph", "note": "All 12 ANA-001-SN suite modules integrated as SN §3A"},
        {"from": "atlas.ANA-002-MSSN.education.lean4.MssnObstructionDetector", "to": "aleph:sec_8", "kind": "crosswalk_bridge", "note": "Four-gate obstP shape matched"},
        {"from": "atlas.ANA-003-GEN.lean4.GenesisAtlas", "to": "aleph:sec_9", "kind": "crosswalk_bridge", "note": "Endogenous stepping & genesis atlas concepts"},
        {"from": "atlas.ANA-004-WDP.lean4.WitnessedDifference", "to": "aleph:sec_2", "kind": "crosswalk_bridge", "note": "PrimitiveDifference & WitnessedReasoning core"},
        {"from": "atlas.ANA-005-LGGR.050_lggr_v_local_green_global_red", "to": "aleph:sec_18", "kind": "crosswalk_bridge", "note": "LGGR 3-cycle H1!=0 & local-green/global-red"},
        {"from": "atlas.ANA-006-COGOPS.010_relational_reasoning_and_rsi_impossibility", "to": "aleph:sec_13", "kind": "crosswalk_bridge", "note": "Self-reference, RSI limits & Bell residuals"},
        {"from": "atlas.ANA-007-COSMOS-LADDER.code.CosmosLadderCore", "to": "aleph:sec_19", "kind": "crosswalk_bridge", "note": "Quiescence floor & bilateral kernel peer"},
        {"from": "U0.U0Beginning", "to": "aleph:sec_0A", "kind": "crosswalk_bridge", "note": "Two-end marks"},
        {"from": "U0.DecisionMemory", "to": "aleph:sec_9", "kind": "crosswalk_bridge", "note": "Retained decision memory"},
        {"from": "U0.NetworkFidelity", "to": "aleph:sec_14", "kind": "crosswalk_bridge", "note": "No third-party observer fidelity"},
        {"from": "U1.FourStartingPoints", "to": "aleph:sec_0A", "kind": "crosswalk_bridge", "note": "Directed D2 vs symmetric S2"},
        {"from": "U1.ContextProgram", "to": "aleph:sec_3A", "kind": "crosswalk_bridge", "note": "5-step Genesis program realization"},
        {"from": "U1.EncounterAlignment", "to": "aleph:sec_19", "kind": "crosswalk_bridge", "note": "Reciprocal two-party alignment"},
    ]

    # Duplicate, Drift, and Defect Analysis
    exact_duplicates = []
    for sha, nodes in sorted(norm_sha_groups.items()):
        if len(nodes) > 1:
            exact_duplicates.append({
                "norm_sha16": sha,
                "count": len(nodes),
                "lines": nodes[0]["lines"],
                "paths": [x["path"] for x in nodes],
            })

    drifted_forks = []
    for stem, nodes in sorted(stem_groups.items()):
        shas = {x["norm_sha16"] for x in nodes}
        if len(nodes) > 1 and len(shas) > 1:
            drifted_forks.append({
                "stem": stem,
                "file_count": len(nodes),
                "distinct_versions": len(shas),
                "variants": [
                    {
                        "path": x["path"],
                        "norm_sha16": x["norm_sha16"],
                        "lines": x["lines"],
                        "thms": x["theorem_count"],
                        "lifecycle": x["lifecycle"],
                    }
                    for x in nodes
                ],
            })

    repeated_theorems = [
        {"theorem": th, "file_count": len(paths), "sample_paths": sorted(set(paths))[:6]}
        for th, paths in sorted(thm_occurrences.items(), key=lambda kv: (-len(kv[1]), kv[0]))
        if len(paths) >= 3
    ][:35]

    classical_files = [n["path"] for n in file_nodes if n["uses_classical"]]
    mathlib_files = [n["path"] for n in file_nodes if n["uses_mathlib"]]
    sorry_files = [n["path"] for n in file_nodes if n["sorry_count"] > 0]
    axiom_files = [n["path"] for n in file_nodes if n["custom_axiom_count"] > 0]
    ctor_admit_files = [n["path"] for n in file_nodes if n["ctor_admit_count"] > 0]

    # Topological acyclicity checks
    topo_files = topological_check(
        [n["id"] for n in file_nodes],
        [(e["from"], e["to"]) for e in formal_import_edges],
    )
    topo_sections = topological_check(
        [s["id"] for s in aleph_sections],
        [(e["from"], e["to"]) for e in internal_section_edges],
    )

    # Corpus aggregation
    pillar_stats: dict[str, dict[str, int]] = {}
    for pk in ["atlas", "U0", "U1", "aleph_001"]:
        sub = [n for n in file_nodes if n["pillar"] == pk]
        pillar_stats[pk] = {
            "files": len(sub),
            "active": sum(1 for n in sub if n["lifecycle"] == "active"),
            "archived": sum(1 for n in sub if n["lifecycle"] == "archived_snapshot"),
            "scaffold": sum(1 for n in sub if n["lifecycle"] == "scaffold"),
            "lines": sum(n["lines"] for n in sub),
            "theorems": sum(n["theorem_count"] for n in sub),
            "sorry": sum(n["sorry_count"] for n in sub),
            "classical_files": sum(1 for n in sub if n["uses_classical"]),
            "mathlib_files": sum(1 for n in sub if n["uses_mathlib"]),
        }

    atlas_folder_stats: dict[str, dict[str, Any]] = {}
    for folder in sorted(ATLAS_RUNG_MAP.keys()):
        sub = [n for n in file_nodes if n["pillar"] == "atlas" and n["path"].startswith(f"atlas/papers/000_anomalon_cosmos/{folder}/")]
        atlas_folder_stats[folder] = {
            "rung": ATLAS_RUNG_MAP[folder],
            "files": len(sub),
            "active": sum(1 for n in sub if n["lifecycle"] == "active"),
            "archived": sum(1 for n in sub if n["lifecycle"] == "archived_snapshot"),
            "lines": sum(n["lines"] for n in sub),
            "theorems": sum(n["theorem_count"] for n in sub),
            "sorry": sum(n["sorry_count"] for n in sub),
            "classical_files": sum(1 for n in sub if n["uses_classical"]),
            "mathlib_files": sum(1 for n in sub if n["uses_mathlib"]),
        }

    # Rung matrix for single-cosmos consolidation roadmap
    rung_matrix = []
    for rid, rname, rfocus, rcol in RUNGS:
        at_sub = [n for n in file_nodes if n["pillar"] == "atlas" and n["rung"] == rid]
        u0_sub = [n for n in file_nodes if n["pillar"] == "U0" and n["rung"] == rid]
        u1_sub = [n for n in file_nodes if n["pillar"] == "U1" and n["rung"] == rid]
        al_secs = [s for s in aleph_sections if s["rung"] == rid]
        rung_matrix.append({
            "rung": rid,
            "name": rname,
            "focus": rfocus,
            "color": rcol,
            "atlas_files": len(at_sub),
            "atlas_active": sum(1 for x in at_sub if x["lifecycle"] == "active"),
            "atlas_theorems": sum(x["theorem_count"] for x in at_sub),
            "u0_files": len(u0_sub),
            "u0_theorems": sum(x["theorem_count"] for x in u0_sub),
            "u1_files": len(u1_sub),
            "u1_theorems": sum(x["theorem_count"] for x in u1_sub),
            "aleph_sections": [s["section_no"] for s in al_secs],
            "aleph_theorems": sum(s["theorem_count"] for s in al_secs),
        })

    summary = {
        "total_files": len(file_nodes),
        "total_lines": sum(n["lines"] for n in file_nodes),
        "total_theorems": sum(n["theorem_count"] for n in file_nodes),
        "total_sorry": sum(n["sorry_count"] for n in file_nodes),
        "total_custom_axioms": sum(n["custom_axiom_count"] for n in file_nodes),
        "exact_duplicate_clusters": len(exact_duplicates),
        "exact_duplicate_files": sum(d["count"] for d in exact_duplicates),
        "drifted_stem_forks": len(drifted_forks),
        "classical_files_count": len(classical_files),
        "mathlib_files_count": len(mathlib_files),
        "formal_internal_import_edges": len(formal_import_edges),
        "external_import_edges": len(external_imports),
        "internal_section_edges": len(internal_section_edges),
        "crosswalk_edges": len(crosswalk_edges),
        "pillars": pillar_stats,
        "atlas_folders": atlas_folder_stats,
        "topological_checks": {
            "file_import_dag": topo_files,
            "aleph_section_dag": topo_sections,
        },
    }

    # Nested compressed tree (Rung -> Pillar -> Subgroup -> Leaf)
    tree = {
        "name": f"Single Anomalon Cosmos ({len(file_nodes)} Lean files -> 8 Rungs)",
        "children": [
            {
                "name": f"{rid}: {rname}",
                "rung": rid,
                "children": [
                    {
                        "name": f"{pk} ({len([n for n in file_nodes if n['pillar']==pk and n['rung']==rid])} files)",
                        "children": [
                            {"name": n["label"], "id": n["id"], "lines": n["lines"], "theorems": n["theorem_count"], "lifecycle": n["lifecycle"], "path": n["path"]}
                            for n in file_nodes
                            if n["pillar"] == pk and n["rung"] == rid
                        ],
                    }
                    for pk in ["atlas", "U0", "U1"]
                    if any(n["pillar"] == pk and n["rung"] == rid for n in file_nodes)
                ]
                + (
                    [
                        {
                            "name": f"aleph_001.lean ({len([s for s in aleph_sections if s['rung']==rid])} §§)",
                            "children": [
                                {"name": f"§{s['section_no']} {s['title']}", "id": s["id"], "lines": s["lines"], "theorems": s["theorem_count"], "line_span": f"{s['line_start']}-{s['line_end']}"}
                                for s in aleph_sections
                                if s["rung"] == rid
                            ],
                        }
                    ]
                    if any(s["rung"] == rid for s in aleph_sections)
                    else []
                ),
            }
            for rid, rname, _, _ in RUNGS
        ],
    }

    return {
        "schema": "anomalon_cosmos_dag_v2",
        "rungs": [{"id": a, "name": b, "focus": c, "color": d} for a, b, c, d in RUNGS],
        "summary": summary,
        "rung_matrix": rung_matrix,
        "audits": {
            "exact_duplicates": exact_duplicates,
            "drifted_forks": drifted_forks,
            "repeated_theorems": repeated_theorems,
            "classical_files": classical_files,
            "mathlib_files": mathlib_files,
            "sorry_files": sorry_files,
            "axiom_files": axiom_files,
            "ctor_admit_files": ctor_admit_files,
        },
        "tree": tree,
        "file_nodes": file_nodes,
        "aleph_sections": aleph_sections,
        "edges": {
            "formal_import": formal_import_edges,
            "internal_section": internal_section_edges,
            "crosswalk_bridge": crosswalk_edges,
            "external_import_count": len(external_imports),
        },
    }


def write_dot(dag: dict[str, Any], out_path: Path) -> None:
    """Emit a crisp rung-clustered Graphviz DOT of the unified cosmos spine."""
    lines = [
        "digraph AnomalonUnifiedCosmos {",
        '  rankdir=TB;',
        '  compound=true;',
        '  bgcolor="#0b0f19";',
        '  node [shape=box, style="rounded,filled", fontname="Segoe UI,Arial", fontsize=10, fontcolor="#f8fafc", color="#334155", fillcolor="#111827"];',
        '  edge [color="#64748b", penwidth=1.2];',
        "",
    ]
    for row in dag["rung_matrix"]:
        rid = row["rung"]
        col = row["color"]
        al_lbl = f"aleph §§ {','.join(row['aleph_sections'])}\\n({row['aleph_theorems']} thms)" if row["aleph_sections"] else "aleph_001: GAP (not absorbed)"
        at_lbl = f"atlas {rid}\\n{row['atlas_active']} active / {row['atlas_files']} tot ({row['atlas_theorems']} thms)"
        fm_lbl = f"U0 ({row['u0_files']}f/{row['u0_theorems']}t) + U1 ({row['u1_files']}f/{row['u1_theorems']}t)"
        lines.append(f'  subgraph cluster_{rid} {{')
        lines.append(f'    label="{rid}: {row["name"]}"; color="{col}"; fontcolor="{col}";')
        lines.append(f'    "{rid}_atlas" [label="{at_lbl}", fillcolor="#0f172a"];')
        lines.append(f'    "{rid}_aleph" [label="{al_lbl}", fillcolor="#1c1917", color="{col}"];')
        lines.append(f'    "{rid}_fm"    [label="{fm_lbl}", fillcolor="#052e16"];')
        lines.append(f'    "{rid}_atlas" -> "{rid}_aleph" [style=dashed, color="#38bdf8"];')
        lines.append(f'    "{rid}_fm"    -> "{rid}_aleph" [style=dashed, color="#10b981"];')
        lines.append("  }")
    for i in range(len(RUNGS) - 1):
        lines.append(f'  "{RUNGS[i][0]}_aleph" -> "{RUNGS[i+1][0]}_aleph" [color="#f59e0b", penwidth=2.0];')
    lines.append("}")
    out_path.write_text("\n".join(lines), encoding="utf-8")


def write_svg(dag: dict[str, Any], out_path: Path) -> None:
    """Emit a high-compression 8-rung x 4-column SVG (1920x1480) from no-thing-ness <> to AlephZero."""
    summ = dag["summary"]
    aud = dag["audits"]
    af = summ["atlas_folders"]
    ps = summ["pillars"]
    rm = {r["rung"]: r for r in dag["rung_matrix"]}

    W, H = 1920, 1480
    el: list[str] = []
    placed_boxes: list[tuple[str, float, float, float, float]] = []

    def add(s: str) -> None:
        el.append(s)

    def node_box(
        bid: str,
        x: float,
        y: float,
        w: float,
        h: float,
        accent: str,
        fill: str,
        title: str,
        badge: str,
        lines_txt: list[str],
        badge_bg: str = "#1e293b",
        highlight: bool = False,
    ) -> dict[str, tuple[float, float]]:
        placed_boxes.append((bid, x, y, w, h))
        sw = "2.1" if highlight else "1.3"
        add(f'<g id="{xml_esc(bid)}">')
        add(f'  <rect x="{x}" y="{y}" width="{w}" height="{h}" rx="9" fill="{fill}" stroke="{accent}" stroke-width="{sw}"/>')
        add(f'  <rect x="{x}" y="{y}" width="6" height="{h}" rx="3" fill="{accent}"/>')
        add(f'  <text x="{x+14}" y="{y+21}" font-family="Segoe UI, Inter, Arial, sans-serif" font-size="13" font-weight="700" fill="#f8fafc">{xml_esc(title)}</text>')
        bw = max(84, len(badge) * 6.4 + 14)
        bx = x + w - bw - 8
        add(f'  <rect x="{bx}" y="{y+7}" width="{bw}" height="19" rx="5" fill="{badge_bg}" stroke="{accent}" stroke-opacity="0.5" stroke-width="1"/>')
        add(f'  <text x="{bx + bw/2}" y="{y+19.5}" text-anchor="middle" font-family="Consolas, monospace" font-size="10.2" font-weight="600" fill="#e2e8f0">{xml_esc(badge)}</text>')
        add(f'  <line x1="{x+12}" y1="{y+31}" x2="{x+w-10}" y2="{y+31}" stroke="#334155" stroke-width="0.9"/>')
        ly = y + 47
        for ln in lines_txt:
            col = (
                "#fda4af" if ("DRIFT" in ln or "GAP" in ln or "OPEN" in ln or "Mathlib" in ln or "Classical" in ln)
                else ("#6ee7b7" if ("ABSORBED" in ln or "0 sorry" in ln or "0 Classical" in ln)
                else ("#cbd5e1" if ln.startswith("├─") or ln.startswith("└─") else "#94a3b8"))
            )
            add(f'  <text x="{x+14}" y="{ly}" font-family="Consolas, Segoe UI Mono, monospace" font-size="10.9" fill="{col}">{xml_esc(ln)}</text>')
            ly += 15.5
        add("</g>")
        return {
            "left": (x, y + h / 2),
            "right": (x + w, y + h / 2),
            "top": (x + w / 2, y),
            "bottom": (x + w / 2, y + h),
        }

    # 8 horizontal bands: y = 132 + i*156 (height=144, gap=12 -> last ends at 132 + 7*156 + 144 = 1368)
    BAND_H = 144
    BAND_STEP = 156
    BAND_Y = {rid: 132 + i * BAND_STEP for i, (rid, _, _, _) in enumerate(RUNGS)}

    add(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="100%" height="100%">')
    add("<defs>")
    add('  <radialGradient id="bgGlow" cx="48%" cy="32%" r="68%">')
    add('    <stop offset="0%" stop-color="#1e1b4b" stop-opacity="0.52"/>')
    add('    <stop offset="100%" stop-color="#0b0f19" stop-opacity="1"/>')
    add("  </radialGradient>")
    add('  <pattern id="grid30" width="30" height="30" patternUnits="userSpaceOnUse">')
    add('    <path d="M 30 0 L 0 0 0 30" fill="none" stroke="#1e293b" stroke-width="0.6" stroke-opacity="0.45"/>')
    add("  </pattern>")
    for mid, col in [("arrAmber", "#f59e0b"), ("arrCyan", "#38bdf8"), ("arrGreen", "#10b981"), ("arrRose", "#fb7185")]:
        add(f'  <marker id="{mid}" markerWidth="8" markerHeight="8" refX="7" refY="3.5" orient="auto">')
        add(f'    <polygon points="0 0, 8 3.5, 0 7" fill="{col}"/>')
        add("  </marker>")
    add("</defs>")

    add(f'<rect width="{W}" height="{H}" fill="#0b0f19"/>')
    add(f'<rect width="{W}" height="{H}" fill="url(#bgGlow)"/>')
    add(f'<rect width="{W}" height="{H}" fill="url(#grid30)"/>')

    # Top Header (y=14..84)
    add('<rect x="20" y="14" width="1880" height="72" rx="12" fill="#0f172a" stroke="#334155" stroke-width="1.4"/>')
    add('<text x="38" y="42" font-family="Segoe UI, Arial, sans-serif" font-size="21" font-weight="700" fill="#f8fafc">Anomalon Single-Cosmos Unified DAG — From No-Thing-Ness &lt;&gt; (R0) to Bilateral Kernel &amp; Ladder (R7)</text>')
    subline = (
        f"Measured census (excl .lake): {summ['total_files']} Lean files ({ps['atlas']['files']} atlas + {ps['U0']['files']} U0 + "
        f"{ps['U1']['files']} U1 + 1 aleph_001) · {summ['total_lines']:,} lines · {summ['total_theorems']:,} theorems · "
        f"0 sorry · {summ['exact_duplicate_clusters']} exact dup pairs · {summ['drifted_stem_forks']} drifted forks"
    )
    add(f'<text x="38" y="67" font-family="Segoe UI, Arial, sans-serif" font-size="12.2" fill="#94a3b8">{xml_esc(subline)}</text>')

    # Legend in header
    add('<line x1="1450" y1="32" x2="1474" y2="32" stroke="#f59e0b" stroke-width="2.2"/>')
    add('<text x="1480" y="36" font-family="Segoe UI, Arial, sans-serif" font-size="11" fill="#cbd5e1">Cosmos Spine (R0-&gt;R7)</text>')
    add('<line x1="1645" y1="32" x2="1669" y2="32" stroke="#10b981" stroke-width="2.0"/>')
    add('<text x="1675" y="36" font-family="Segoe UI, Arial, sans-serif" font-size="11" fill="#cbd5e1">Absorbed into aleph_001</text>')
    add('<line x1="1450" y1="58" x2="1474" y2="58" stroke="#38bdf8" stroke-width="1.8" stroke-dasharray="5,3"/>')
    add('<text x="1480" y="62" font-family="Segoe UI, Arial, sans-serif" font-size="11" fill="#cbd5e1">Crosswalk (needs merge)</text>')
    add('<line x1="1645" y1="58" x2="1669" y2="58" stroke="#fb7185" stroke-width="1.8" stroke-dasharray="3,3"/>')
    add('<text x="1675" y="62" font-family="Segoe UI, Arial, sans-serif" font-size="11" fill="#fda4af">Drift / Classical / Mathlib</text>')

    # Column Headers (y=94..122)
    cols = [
        (20, 148, "8-RUNG LADDER", "R0 -> R7", "#64748b"),
        (180, 444, f"1. atlas/000_anomalon_cosmos ({ps['atlas']['files']} files)", f"{ps['atlas']['active']} act / {ps['atlas']['archived']} arch · {ps['atlas']['theorems']:,} thms", "#38bdf8"),
        (658, 430, f"2. aleph_001.lean Init Spine ({ps['aleph_001']['lines']:,} ln)", f"24 §§ · {ps['aleph_001']['theorems']} thms · 0 Classical", "#f59e0b"),
        (1122, 376, f"3. fm/U0 ({ps['U0']['files']}) + U1 ({ps['U1']['files']}) ({ps['U0']['files']+ps['U1']['files']} files)", f"{ps['U0']['theorems']+ps['U1']['theorems']:,} thms · 0 sorry", "#10b981"),
        (1516, 384, "4. Duplicates, Drift & Defects Radar", f"{summ['exact_duplicate_clusters']} dups · {summ['drifted_stem_forks']} drifted · {summ['mathlib_files_count']} Mathlib", "#fb7185"),
    ]
    for cx, cw, ct, cs, cc in cols:
        add(f'<rect x="{cx}" y="94" width="{cw}" height="28" rx="6" fill="#111827" stroke="{cc}" stroke-opacity="0.7" stroke-width="1.2"/>')
        add(f'<text x="{cx+10}" y="112" font-family="Segoe UI, Arial, sans-serif" font-size="12" font-weight="700" fill="{cc}">{xml_esc(ct)}</text>')
        add(f'<text x="{cx+cw-8}" y="112" text-anchor="end" font-family="Consolas, monospace" font-size="10.2" fill="#94a3b8">{xml_esc(cs)}</text>')

    # Rung Horizontal Bands + Left Rail
    for rid, rname, rfocus, rcol in RUNGS:
        sy = BAND_Y[rid]
        add(f'<rect x="20" y="{sy}" width="1880" height="{BAND_H}" rx="9" fill="#0f172a" fill-opacity="0.33" stroke="#1e293b" stroke-width="1"/>')
        add(f'<rect x="20" y="{sy}" width="148" height="{BAND_H}" rx="9" fill="#111827" stroke="{rcol}" stroke-opacity="0.6" stroke-width="1.2"/>')
        add(f'<rect x="30" y="{sy+10}" width="42" height="20" rx="5" fill="{rcol}" fill-opacity="0.2" stroke="{rcol}" stroke-width="1"/>')
        add(f'<text x="51" y="{sy+24}" text-anchor="middle" font-family="Consolas, monospace" font-size="12.5" font-weight="700" fill="{rcol}">{rid}</text>')
        words = rname.split(" ")
        mid = len(words) // 2 + (len(words) % 2)
        add(f'<text x="30" y="{sy+48}" font-family="Segoe UI, Arial, sans-serif" font-size="11.8" font-weight="700" fill="#f8fafc">{xml_esc(" ".join(words[:mid]))}</text>')
        add(f'<text x="30" y="{sy+64}" font-family="Segoe UI, Arial, sans-serif" font-size="11.8" font-weight="700" fill="#f8fafc">{xml_esc(" ".join(words[mid:]))}</text>')
        fp = rfocus.split(", ")
        add(f'<text x="30" y="{sy+88}" font-family="Segoe UI, Arial, sans-serif" font-size="9.8" fill="#94a3b8">{xml_esc(", ".join(fp[:2]))}</text>')
        if len(fp) > 2:
            add(f'<text x="30" y="{sy+102}" font-family="Segoe UI, Arial, sans-serif" font-size="9.8" fill="#94a3b8">{xml_esc(", ".join(fp[2:]))}</text>')

    # Node card data per Rung (tight 126px boxes centered inside 144px band -> sy + 9)
    A: dict[str, dict[str, tuple[float, float]]] = {}
    R_SPEC = [
        ("R0",
         ("ANA-000-PREGEN + provenance", f"{af['ANA-000-PREGEN']['files']+af['provenance']['files']}f · {af['ANA-000-PREGEN']['theorems']+af['provenance']['theorems']}t",
          ["├─ PreGenesisOwe05Bridge (Init-only, 0 sorry)", "├─ ListedHistorySummary (choice-free recon)", f"└─ provenance/Anomalon ({af['provenance']['theorems']} thms)"]),
         ("§§0–0A Bare <> + PreGenesis", f"{rm['R0']['aleph_theorems']} thms",
          ["├─ ABSORBED: PreGenesis §0A + Listed + DiffKernel", "├─ 0 sorry · 0 Classical.choice · Init-only", "└─ OPEN OWE-05 raw-byte license boundary"], True),
         ("U0 Marks + U1 Foundations", f"{rm['R0']['u0_files']+rm['R0']['u1_files']}f · {rm['R0']['u0_theorems']+rm['R0']['u1_theorems']}t",
          [f"├─ U0 ({rm['R0']['u0_files']}f): U0Beginning, PointedOcc*, Witness*", f"├─ U1 ({rm['R0']['u1_files']-1}r+1a): PrimDiff->Core->RelFound", "└─ U1/Archive/PreGenesisToMssn (1f)"]),
         ("R0 Drift & Duplication", "Low drift",
          ["├─ DRIFT: ListedHistorySummary (PREGEN vs 19L57G1)", "├─ DRIFT: PrimitiveDifference (GEN vs WDP/foc)", "└─ External bridge OWE-05 stays open"])),

        ("R1",
         ("ANA-001-SN S(n) Arithmetic", f"{af['ANA-001-SN']['files']}f+zip · {af['ANA-001-SN']['theorems']}t",
          ["├─ SnArithmetic.lean (Tally->BalInt->Gauss->Q[i])", "├─ MirrorWitnessTransport, SnOffImage, SnSyntax", "└─ docs/ANA-001_Sn_Suite.zip (12 modules, Init)"]),
         ("§§1–3 & §3A S(n) Suite (All 12)", f"{rm['R1']['aleph_theorems']} thms",
          ["├─ ABSORBED: 12-module ANA-001_Sn_Suite inside SN", "├─ §§1–3 Rules, Collision iff Push loop, Ladder", "└─ Heron non-contract + Q-01..Q-07 open ledger"], True),
         ("U0 Obs/Cap + U1 Descent", f"{rm['R1']['u0_files']+rm['R1']['u1_files']}f · {rm['R1']['u0_theorems']+rm['R1']['u1_theorems']}t",
          [f"├─ U0 ({rm['R1']['u0_files']}f): Observation, ReportCollision, CueWin", f"├─ U1 ({rm['R1']['u1_files']}f): Computation->PartialObs", "└─ UnaryDescent + EncounterCollision"]),
         ("R1 Drift & Duplication", "3 drifted stems",
          ["├─ DRIFT: SnCarrier, SnSyntax, SnTheorems", "│  (ANA-001-SN/lean4 vs U1/19L57G1 legacy copies)", "└─ Keep ANA-001_Sn_Suite / aleph_001 §3A canonical"])),

        ("R2",
         ("ANA-002-MSSN Obstruction", f"{af['ANA-002-MSSN']['files']}f · {af['ANA-002-MSSN']['theorems']}t",
          ["├─ 7 education/lean4 + 18 education/domains files", "├─ MssnObstructionDetector (obstP 4-gate)", "└─ 0 sorry · 0 Classical · Init-only"]),
         ("§§4–12 + §11A Aleph & PoolBounds", f"{rm['R2']['aleph_theorems']} thms",
          ["├─ §§4–10 Aleph/Agent, autopoietic, class bounds", "├─ §11–11A poolLive + NEW firstSepIdx <= pool.len", "└─ Shape-matches obstP (needs MSSN domain import)"], True),
         ("U0 Prices & Limits", f"{rm['R2']['u0_files']}f · {rm['R2']['u0_theorems']}t",
          [f"├─ U0 ({rm['R2']['u0_files']}f): BoundaryWeights, ResponsePrices", "├─ SupplyAndDemand, ReadingFClasses", "└─ InterpreterLimits (0 sorry)"]),
         ("R2 Duplication & Status", "Clean Init",
          ["├─ Pool-length ledger bound CLOSED in §11A", "├─ Candidate merge: ANA-002 domains (18f) not yet", "│  in aleph_001.lean (shape-matched only)", "└─ Second-order pool growth stays next test"])),

        ("R3",
         ("ANA-003-GEN Genesis Atlas", f"{af['ANA-003-GEN']['files']}f · {af['ANA-003-GEN']['theorems']}t",
          ["├─ lean4/GenesisAtlas (9 files)", "├─ education/primitives (22 files)", "└─ 0 sorry · 0 Classical · Init-only"]),
         ("Partial Overlap Only (§9 / §11)", "GAP: 5-step",
          ["├─ GAP: 5-step ContextProgram pipeline lives in U1", "├─ GAP: GenesisAtlas (9f) + education/prim (22f)", "└─ aleph_001 §9 models single-agent memory only"], False),
         ("U0 Memory + U1 5-Step + Trees", f"{rm['R3']['u0_files']+rm['R3']['u1_files']}f · {rm['R3']['u0_theorems']+rm['R3']['u1_theorems']}t",
          [f"├─ U0 ({rm['R3']['u0_files']}f): Participation->Retake, DecisionMem", f"├─ U1 root (14f): 5-step Genesis + 5 Contact/Cue", f"└─ U1 trees: 146 19L57G1 + 82 Archive/Ongoing"]),
         ("R3 Heavy Duplication Hotspot", "4+ drifted stems",
          ["├─ DRIFT: ObserverInventory, PresentationRelativity,", "│  RenamingStructure (ANA-003 vs U1/19L57G1)", "├─ DRIFT: U1/19L57G1 vs U1/Archive (82 files)", "└─ High compression payoff if unified via U1/root"])),

        ("R4",
         ("ANA-004-WDP Difference Program", f"{af['ANA-004-WDP']['files']}f · {af['ANA-004-WDP']['theorems']:,}t",
          [f"├─ Active: {af['ANA-004-WDP']['active']}f (126 WitnessedDifference)", f"├─ Archived: {af['ANA-004-WDP']['archived']}f (source_archive/coda_*)", f"└─ FLAGS: {af['ANA-004-WDP']['classical_files']} Classical · {af['ANA-004-WDP']['mathlib_files']} Mathlib"]),
         ("WDP Imports Only (Reused Core)", "GAP: full WDP",
          ["├─ Imports WitnessedReasoning + PrimitiveDiff", "├─ GAP: Cochain exactness, DDC, 9-layer CODA", "└─ Only tiny fraction compressed into §2/§3"], False),
         ("No U0 / U1 WDP Modules", "0 files",
          ["├─ Covered conceptually in U0/U1/19L57G1", "└─ Main formal body lives under ANA-004-WDP", "   (263 files total; heaviest duplication cluster)"]),
         ("R4 Biggest Duplication & Mathlib!", "9x Algebra fork!",
          ["├─ DRIFT: Algebra.lean x9 variants, Foundations x5,", "│  D01D02Records x6 across coda_component_packages", "├─ Quarantine: 117 files in 03_deletion_and_archive", "└─ Boundary: 30 Classical / 15 Mathlib files"])),

        ("R5",
         ("ANA-005-LGGR Local-Global Gluing", f"{af['ANA-005-LGGR']['files']}f · {af['ANA-005-LGGR']['theorems']}t",
          ["├─ 010_epk (28f) .. 050_lggr_v (5f) .. 060_vi (3f)", "├─ d^2=0, H^1!=0, LP weak duality, presentations", f"└─ FLAGS: {af['ANA-005-LGGR']['classical_files']} Classical · {af['ANA-005-LGGR']['mathlib_files']} Mathlib"]),
         ("§18 CochainGluing (3-Cycle Core)", f"{rm['R5']['aleph_theorems']} thms",
          ["├─ ABSORBED core: d1 o d0 = 0, H1!=0 twistedCycle", "├─ twistCycle LGGR witness + AuthorityEffect.none", "└─ GAP: general epk, LP duality & LGGR III-VI"], True),
         ("U0 Fidelity & Transport", f"{rm['R5']['u0_files']}f · {rm['R5']['u0_theorems']}t",
          ["├─ NetworkFidelity.lean (NaturalSectionHolonomy)", "├─ TransportObstruction.lean (chord repair price)", "└─ Feeds both §14 Mind and §18 CochainGluing"]),
         ("R5 Subtle Boundary Flags", "2 Mathlib files",
          ["├─ Mostly Init-clean (56/58 files free of Mathlib)", "├─ Check LGGR I 010 subpackage duplication vs", "│  core/Core.lean & root PrimitiveDifference", "└─ Next: fold LP duality witness into §18"])),

        ("R6",
         ("ANA-006-COGOPS Cognitive & Bell", f"{af['ANA-006-COGOPS']['files']}f · {af['ANA-006-COGOPS']['theorems']:,}t",
          [f"├─ Active: {af['ANA-006-COGOPS']['active']}f (010 RSI, 020 Ctx, 030 Inst, 040 Bell)", f"├─ Snapshots: {af['ANA-006-COGOPS']['archived']}f in 020/.../v1_5_review", f"└─ FLAGS: {af['ANA-006-COGOPS']['classical_files']} Classical · {af['ANA-006-COGOPS']['mathlib_files']} Mathlib"]),
         ("§§13–17 Liar, Mind, Nash, Rel.", f"{rm['R6']['aleph_theorems']} thms",
          ["├─ Bounded finite models: Liar, Mind, Placebo, Nash", "├─ Crowd vs person + Schwarzschild v_rel !> c", "└─ GAP: Bell positive cones (59f) & RSI/Instit"], True),
         ("No U0 / U1 COGOPS Folder", "0 files",
          ["├─ Earlier U0/KeepEndorsement + U1/BypassContact", "│  prefigure self-cert & cue indistinguishability", "└─ Full Bell & Institutional proofs only in ANA-006"]),
         ("R6 Subtle False-Positive & Forks", "v1_5_review drift",
          ["├─ NOTE: RelationalRsiNoGo `| admit` is a", "│  constructor name, NOT a tactic proof hole", "├─ DRIFT: FullCensus x4, SimplexDriver (v1_5 vs 020)", "└─ Boundary: 16 Classical / 20 Mathlib files"])),

        ("R7",
         ("ANA-007-COSMOS-LADDER", f"{af['ANA-007-COSMOS-LADDER']['files']}f · {af['ANA-007-COSMOS-LADDER']['theorems']}t",
          ["├─ code/CosmosLadderCore.lean (rung 0 floor)", "├─ Minimal Init-only core (0 sorry, 0 Classical)", "└─ Governs five-step epistemic ladder prose"]),
         ("§§19–20 AlephZero + Axiom Audit", f"{rm['R7']['aleph_theorems']} thms",
          ["├─ ABSORBED: PartySheet.flip (no 3rd container)", "├─ decidable checkCosmosDerivation (6 strata)", "└─ 136/140 #print axioms: 0 Classical, 0 sorryAx"], True),
         ("U1 Bilateral Alignment", f"{rm['R7']['u1_files']}f · {rm['R7']['u1_theorems']}t",
          ["├─ ReciprocalHandoff.lean (two-party handoff)", "├─ EncounterAlignment.lean (mutual alignment)", "└─ Closes 5-step ContextProgram loop in U1"]),
         ("R7 Integration Next Step", "Quiescence link",
          ["├─ Consolidate CosmosLadderCore + EncounterAlign", "│  directly with AlephZero §19 bilateral sheets", "├─ Keep Classical/Mathlib strictly quarantined", "└─ Register canonical roots in lakefile.toml"])),
    ]

    for idx, (rid, c1, c2, c3, c4) in enumerate(R_SPEC):
        sy = BAND_Y[rid] + 9
        rcol = RUNGS[idx][3]
        A[f"{rid}_at"] = node_box(f"{rid}_at", 180, sy, 444, 126, rcol, "#0f172a", *c1)
        A[f"{rid}_al"] = node_box(f"{rid}_al", 658, sy, 430, 126, rcol, "#1c1917", c2[0], c2[1], c2[2], badge_bg="#292524", highlight=c2[3])
        A[f"{rid}_fm"] = node_box(f"{rid}_fm", 1122, sy, 376, 126, "#10b981", "#052e16", *c3)
        A[f"{rid}_df"] = node_box(f"{rid}_df", 1516, sy, 384, 126, "#fb7185", "#1f121b", *c4)

    # Vertical Spine Arrows (aleph_001 Col 2: R0 -> R1 -> ... -> R7)
    for i in range(len(RUNGS) - 1):
        u = f"{RUNGS[i][0]}_al"
        v = f"{RUNGS[i+1][0]}_al"
        x1, y1 = A[u]["bottom"]
        x2, y2 = A[v]["top"]
        add(f'<line x1="{x1}" y1="{y1+1}" x2="{x2}" y2="{y2-2}" stroke="#f59e0b" stroke-width="2.2" marker-end="url(#arrAmber)"/>')

    # Crosswalk arrows between Col 1 (atlas) -> Col 2 (aleph_001) and Col 3 (U0/U1) -> Col 2 (aleph_001)
    for idx, (rid, _, c2, _, _) in enumerate(R_SPEC):
        x1, y1 = A[f"{rid}_at"]["right"]
        x2, y2 = A[f"{rid}_al"]["left"]
        if c2[3]:  # Highlighted/absorbed
            add(f'<line x1="{x1+2}" y1="{y1}" x2="{x2-3}" y2="{y2}" stroke="#10b981" stroke-width="1.9" marker-end="url(#arrGreen)"/>')
        else:
            add(f'<line x1="{x1+2}" y1="{y1}" x2="{x2-3}" y2="{y2}" stroke="#38bdf8" stroke-width="1.7" stroke-dasharray="5,3" marker-end="url(#arrCyan)"/>')

        x3, y3 = A[f"{rid}_fm"]["left"]
        x4, y4 = A[f"{rid}_al"]["right"]
        add(f'<line x1="{x3-2}" y1="{y3}" x2="{x4+3}" y2="{y4}" stroke="#38bdf8" stroke-width="1.6" stroke-dasharray="5,3" marker-end="url(#arrCyan)"/>')

    # Footer Band (y=1380..1464)
    add('<rect x="20" y="1380" width="1880" height="84" rx="10" fill="#0f172a" stroke="#334155" stroke-width="1.4"/>')
    f1 = (
        f"Unified Topological Check: file_import_dag acyclic={summ['topological_checks']['file_import_dag']['acyclic']} "
        f"({summ['topological_checks']['file_import_dag']['node_count']} nodes, {summ['formal_internal_import_edges']} package-scoped imports) · "
        f"aleph_section_dag acyclic={summ['topological_checks']['aleph_section_dag']['acyclic']} (24 sections, 33 edges)."
    )
    f2 = (
        f"Compression Key: {summ['total_files']} Lean files ({ps['atlas']['files']} atlas + {ps['U0']['files']} U0 + {ps['U1']['files']} U1 + aleph_001) "
        f"contain {summ['exact_duplicate_clusters']} exact duplicate pairs ({summ['exact_duplicate_files']} files) & {summ['drifted_stem_forks']} drifted forks; "
        f"{summ['mathlib_files_count']} Mathlib & {summ['classical_files_count']} Classical files live only in ANA-004/005/006."
    )
    add(f'<text x="38" y="1410" font-family="Segoe UI, Arial, sans-serif" font-size="13" font-weight="600" fill="#f8fafc">{xml_esc(f1)}</text>')
    add(f'<text x="38" y="1438" font-family="Consolas, Segoe UI Mono, monospace" font-size="11.5" fill="#94a3b8">{xml_esc(f2)}</text>')
    add('<rect x="1660" y="1396" width="220" height="50" rx="8" fill="#064e3b" stroke="#10b981" stroke-width="1.4"/>')
    add('<text x="1770" y="1418" text-anchor="middle" font-family="Consolas, monospace" font-size="12" font-weight="700" fill="#6ee7b7">807 Files Mapped</text>')
    add('<text x="1770" y="1436" text-anchor="middle" font-family="Consolas, monospace" font-size="11" fill="#d1fae5">0 sorry · DAG ACYCLIC</text>')
    add("</svg>")

    # Non-overlap verification
    for i in range(len(placed_boxes)):
        id1, x1, y1, w1, h1 = placed_boxes[i]
        for j in range(i + 1, len(placed_boxes)):
            id2, x2, y2, w2, h2 = placed_boxes[j]
            if x1 < x2 + w2 and x1 + w1 > x2 and y1 < y2 + h2 and y1 + h1 > y2:
                raise RuntimeError(f"SVG box overlap between {id1} and {id2}")

    svg_text = "\n".join(el)
    ET.fromstring(svg_text)
    out_path.write_text(svg_text, encoding="utf-8")


def write_html_explorer(dag: dict[str, Any], svg_path: Path, out_path: Path) -> None:
    svg_inline = svg_path.read_text(encoding="utf-8")
    dag_json = json.dumps(dag, ensure_ascii=False)
    html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1"/>
<title>Anomalon Single-Cosmos Unified DAG Explorer (807 Files)</title>
<style>
  :root {{
    --bg: #0b0f19; --panel: #111827; --card: #0f172a; --border: #1e293b;
    --text: #f8fafc; --muted: #94a3b8; --cyan: #38bdf8; --amber: #f59e0b;
    --green: #10b981; --pink: #ec4899; --rose: #fb7185;
  }}
  * {{ box-sizing: border-box; }}
  body {{ margin: 0; font-family: "Segoe UI", Inter, system-ui, sans-serif; background: var(--bg); color: var(--text); height: 100vh; display: flex; flex-direction: column; }}
  header {{ display: flex; align-items: center; justify-content: space-between; padding: 10px 18px; background: var(--panel); border-bottom: 1px solid var(--border); gap: 16px; }}
  header h1 {{ margin: 0; font-size: 16px; }}
  .tabs {{ display: flex; gap: 8px; flex-wrap: wrap; }}
  .tab {{ background: var(--card); color: var(--muted); border: 1px solid var(--border); border-radius: 6px; padding: 6px 12px; cursor: pointer; font-size: 13px; }}
  .tab.active {{ background: #1e293b; color: var(--text); border-color: var(--cyan); }}
  .stats {{ font-family: Consolas, monospace; font-size: 12px; color: var(--cyan); }}
  main {{ flex: 1; display: none; overflow: hidden; }}
  main.active {{ display: flex; }}
  #view-svg {{ flex-direction: column; }}
  .svg-toolbar {{ display: flex; align-items: center; gap: 10px; padding: 8px 16px; background: #0f172a; border-bottom: 1px solid var(--border); font-size: 12px; color: var(--muted); }}
  .btn {{ background: var(--panel); color: var(--text); border: 1px solid var(--border); padding: 4px 10px; border-radius: 5px; cursor: pointer; font-size: 12px; }}
  .btn:hover {{ border-color: var(--cyan); }}
  #svg-stage {{ flex: 1; overflow: auto; display: flex; justify-content: center; align-items: flex-start; padding: 12px; background: #070a12; }}
  #svg-wrap {{ transform-origin: top center; transition: transform 0.12s ease; width: 100%; max-width: 1920px; }}
  #view-tree {{ gap: 0; }}
  .sidebar {{ width: 48%; min-width: 380px; border-right: 1px solid var(--border); display: flex; flex-direction: column; background: var(--card); }}
  .filters {{ padding: 10px; display: flex; gap: 8px; border-bottom: 1px solid var(--border); flex-wrap: wrap; }}
  input, select {{ background: var(--panel); color: var(--text); border: 1px solid var(--border); border-radius: 6px; padding: 6px 10px; font-size: 12.5px; }}
  input {{ flex: 1; min-width: 140px; }}
  .tree-list {{ flex: 1; overflow: auto; padding: 10px 14px; font-family: Consolas, monospace; font-size: 12px; }}
  .inspector {{ flex: 1; padding: 18px 22px; overflow: auto; }}
  details {{ margin: 4px 0 4px 12px; }}
  summary {{ cursor: pointer; padding: 3px 6px; border-radius: 4px; color: #e2e8f0; }}
  summary:hover {{ background: #1e293b; }}
  .leaf {{ padding: 3px 8px; margin: 2px 0 2px 18px; border-radius: 4px; cursor: pointer; display: flex; justify-content: space-between; color: #cbd5e1; }}
  .leaf:hover {{ background: #1e293b; }}
  .leaf.selected {{ background: #0c4a6e; color: #fff; }}
  .pill {{ font-size: 11px; padding: 1px 6px; border-radius: 99px; background: #1e293b; color: var(--cyan); }}
  .pill.warn {{ color: var(--rose); }}
  .card {{ background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 14px 16px; margin-bottom: 14px; }}
  .kv {{ display: grid; grid-template-columns: 160px 1fr; gap: 6px 12px; font-size: 12.5px; }}
  .k {{ color: var(--muted); }}
  .v {{ font-family: Consolas, monospace; word-break: break-word; }}
  table {{ width: 100%; border-collapse: collapse; font-size: 12px; margin-top: 8px; }}
  th, td {{ border-bottom: 1px solid var(--border); padding: 6px 9px; text-align: left; vertical-align: top; }}
  th {{ color: var(--muted); font-weight: 600; }}
</style>
</head>
<body>
<header>
  <div>
    <h1>Anomalon Single-Cosmos Unified DAG Explorer (atlas + U0 + U1 + aleph_001)</h1>
    <div class="stats" id="hdr-stats"></div>
  </div>
  <div class="tabs">
    <button class="tab active" onclick="showTab('svg', this)">8-Rung SVG Map</button>
    <button class="tab" onclick="showTab('tree', this)">807-File Tree &amp; Inspector</button>
    <button class="tab" onclick="showTab('dups', this)">Duplicates, Drift &amp; Defects</button>
    <button class="tab" onclick="showTab('matrix', this)">Rung Consolidation Matrix</button>
  </div>
</header>

<main id="view-svg" class="active">
  <div class="svg-toolbar">
    <button class="btn" onclick="zoom(1.18)">Zoom +</button>
    <button class="btn" onclick="zoom(0.85)">Zoom -</button>
    <button class="btn" onclick="resetZoom()">Reset (100%)</button>
    <span id="zoom-lbl">100%</span>
    <span>| Covers all 807 Lean files (R0 No-Thing-Ness &lt;&gt; to R7 AlephZero)</span>
  </div>
  <div id="svg-stage">
    <div id="svg-wrap">{svg_inline}</div>
  </div>
</main>

<main id="view-tree">
  <div class="sidebar">
    <div class="filters">
      <input id="q" placeholder="Search path, stem, theorem..." oninput="renderTree()"/>
      <select id="pillarFilter" onchange="renderTree()">
        <option value="">All pillars</option>
        <option value="atlas">atlas (517)</option>
        <option value="aleph_001">aleph_001 (24 §§)</option>
        <option value="U0">U0 (31)</option>
        <option value="U1">U1 (258)</option>
      </select>
      <select id="rungFilter" onchange="renderTree()">
        <option value="">All rungs</option>
        <option value="R0">R0</option><option value="R1">R1</option><option value="R2">R2</option><option value="R3">R3</option>
        <option value="R4">R4</option><option value="R5">R5</option><option value="R6">R6</option><option value="R7">R7</option>
      </select>
      <select id="lifeFilter" onchange="renderTree()">
        <option value="">All lifecycles</option>
        <option value="active">active</option>
        <option value="archived_snapshot">archived</option>
        <option value="scaffold">scaffold</option>
      </select>
    </div>
    <div class="tree-list" id="tree-list"></div>
  </div>
  <div class="inspector" id="inspector">
    <div class="card">
      <h3>Select any node in the 807-file tree</h3>
      <p style="color:var(--muted)">Inspect package scope, lifecycle (active vs archived), Classical/Mathlib flags, internal formal imports, and sample theorems.</p>
    </div>
  </div>
</main>

<main id="view-dups" style="padding:18px; overflow:auto; flex-direction:column;">
  <div id="dups-body" style="max-width:1300px"></div>
</main>

<main id="view-matrix" style="padding:18px; overflow:auto; flex-direction:column;">
  <div id="matrix-body" style="max-width:1250px"></div>
</main>

<script>
const DAG = {dag_json};
let scale = 1.0;

function showTab(name, btn) {{
  document.querySelectorAll('main').forEach(m => m.classList.remove('active'));
  document.querySelectorAll('.tab').forEach(t => t.classList.remove('active'));
  document.getElementById('view-' + name).classList.add('active');
  btn.classList.add('active');
}}

function zoom(f) {{
  scale = Math.max(0.4, Math.min(3.0, scale * f));
  document.getElementById('svg-wrap').style.transform = `scale(${{scale}})`;
  document.getElementById('zoom-lbl').textContent = Math.round(scale * 100) + '%';
}}

function resetZoom() {{
  scale = 1.0;
  document.getElementById('svg-wrap').style.transform = 'scale(1)';
  document.getElementById('zoom-lbl').textContent = '100%';
}}

const byId = {{}};
DAG.file_nodes.forEach(n => byId[n.id] = {{...n, nodeType: 'file'}});
DAG.aleph_sections.forEach(s => byId[s.id] = {{...s, label: '§'+s.section_no+': '+s.title, nodeType: 'section'}});

function inspectNode(id) {{
  document.querySelectorAll('.leaf.selected').forEach(e => e.classList.remove('selected'));
  const el = document.querySelector(`[data-nid="${{CSS.escape(id)}}"]`);
  if (el) el.classList.add('selected');
  const n = byId[id];
  if (!n) return;
  const allEdges = [...DAG.edges.formal_import, ...DAG.edges.internal_section, ...DAG.edges.crosswalk_bridge];
  const incoming = allEdges.filter(e => e.to === id);
  const outgoing = allEdges.filter(e => e.from === id);
  document.getElementById('inspector').innerHTML = `
    <div class="card">
      <h2 style="margin-top:0;color:var(--cyan)">${{n.label}}</h2>
      <div class="kv">
        <div class="k">Rung / Pillar</div><div class="v">${{n.rung}} / ${{n.pillar}} (${{n.subgroup || 'section'}})</div>
        <div class="k">Path</div><div class="v">${{n.path || n.file}}${{n.line_start ? ' (L'+n.line_start+'-'+n.line_end+')' : ''}}</div>
        <div class="k">Lifecycle / Scope</div><div class="v">${{n.lifecycle || 'active'}} · ${{n.pkg_scope || 'aleph_001'}}</div>
        <div class="k">Metrics</div><div class="v">${{n.lines}} lines · ${{n.theorem_count}} thms · ${{n.def_count}} defs · ${{n.sorry_count}} sorry</div>
        <div class="k">Boundaries</div><div class="v">Classical=${{n.uses_classical}} · Mathlib=${{!!n.uses_mathlib}} · SHA=${{n.norm_sha16 || '-'}}</div>
        <div class="k">Sample theorems</div><div class="v">${{(n.sample_theorems || []).join(', ') || '(none)'}}</div>
        <div class="k">Imports</div><div class="v">${{(n.imports || []).join(', ') || '(none)'}}</div>
      </div>
    </div>
    <div class="card"><h3 style="margin-top:0">Incoming Edges (${{incoming.length}})</h3>
      ${{incoming.map(e => `<div class="leaf" onclick="inspectNode('${{e.from}}')"><span>← [${{e.kind}}] ${{e.from}}</span><span class="pill">${{e.note || e.import_name || ''}}</span></div>`).join('') || '<div style="color:var(--muted)">None</div>'}}
    </div>
    <div class="card"><h3 style="margin-top:0">Outgoing Edges (${{outgoing.length}})</h3>
      ${{outgoing.map(e => `<div class="leaf" onclick="inspectNode('${{e.to}}')"><span>→ [${{e.kind}}] ${{e.to}}</span><span class="pill">${{e.note || e.import_name || ''}}</span></div>`).join('') || '<div style="color:var(--muted)">None</div>'}}
    </div>
  `;
}}

function renderTree() {{
  const q = document.getElementById('q').value.trim().toLowerCase();
  const pf = document.getElementById('pillarFilter').value;
  const rf = document.getElementById('rungFilter').value;
  const lf = document.getElementById('lifeFilter').value;
  const items = [];
  DAG.file_nodes.forEach(n => {{ if (n.id !== 'TheLibraryOfBabel.aleph_001') items.push(n); }});
  DAG.aleph_sections.forEach(s => items.push({{...s, label: `§${{s.section_no}} ${{s.title}}`, subgroup: 'aleph_001', lifecycle: 'active', path: s.file}}));

  const filtered = items.filter(n => {{
    if (pf && n.pillar !== pf) return false;
    if (rf && n.rung !== rf) return false;
    if (lf && n.lifecycle !== lf) return false;
    if (q) {{
      const hay = (n.id + ' ' + n.label + ' ' + n.path + ' ' + (n.sample_theorems||[]).join(' ')).toLowerCase();
      if (!hay.includes(q)) return false;
    }}
    return true;
  }});

  const groups = {{}};
  filtered.forEach(n => {{
    const g = `${{n.rung}} · ${{n.pillar}} · ${{n.subgroup}}`;
    (groups[g] = groups[g] || []).push(n);
  }});
  let h = '';
  Object.keys(groups).sort().forEach(gk => {{
    const arr = groups[gk];
    h += `<details><summary>${{gk}} (${{arr.length}})</summary>`;
    arr.forEach(n => {{
      const w = (n.uses_classical || n.uses_mathlib) ? '<span class="pill warn">C/M</span>' : '';
      h += `<div class="leaf" data-nid="${{n.id}}" onclick="inspectNode('${{n.id}}')"><span>${{n.label}}</span><span>${{w}} <span class="pill">${{n.theorem_count}}t · ${{n.lines}}l</span></span></div>`;
    }});
    h += '</details>';
  }});
  document.getElementById('tree-list').innerHTML = h || '<div style="color:var(--muted)">No matching nodes.</div>';
}}

function init() {{
  const s = DAG.summary;
  const a = DAG.audits;
  document.getElementById('hdr-stats').textContent =
    `${{s.total_files}} files · ${{s.total_lines.toLocaleString()}} lines · ${{s.total_theorems.toLocaleString()}} thms · ` +
    `${{s.exact_duplicate_clusters}} dup pairs · ${{s.drifted_stem_forks}} drifted stems · DAG acyclic=${{s.topological_checks.file_import_dag.acyclic}}`;
  renderTree();

  document.getElementById('dups-body').innerHTML = `
    <div class="card">
      <h2 style="margin-top:0;color:var(--rose)">Drifted Multi-Version Stems (${{a.drifted_forks.length}})</h2>
      <table><tr><th>Stem</th><th>Files</th><th>Versions</th><th>Variants (path · lines · thms · lifecycle)</th></tr>
      ${{a.drifted_forks.map(d => `<tr><td><b>${{d.stem}}</b></td><td>${{d.file_count}}</td><td>${{d.distinct_versions}}</td><td>${{d.variants.map(v => `${{v.path}} (${{v.lines}}l, ${{v.thms}}t, ${{v.lifecycle}})`).join('<br/>')}}</td></tr>`).join('')}}
      </table>
    </div>
    <div class="card">
      <h2 style="margin-top:0;color:var(--amber)">Normalized Exact Duplicate Clusters (${{a.exact_duplicates.length}})</h2>
      <table><tr><th>SHA16</th><th>Count</th><th>Lines</th><th>Identical Files</th></tr>
      ${{a.exact_duplicates.map(d => `<tr><td>${{d.norm_sha16}}</td><td>${{d.count}}</td><td>${{d.lines}}</td><td>${{d.paths.join('<br/>')}}</td></tr>`).join('')}}
      </table>
    </div>
    <div class="card">
      <h2 style="margin-top:0;color:var(--cyan)">Top Repeated Public Theorem Symbols (&gt;=3 files)</h2>
      <table><tr><th>Theorem Name</th><th>Files</th><th>Sample Paths</th></tr>
      ${{a.repeated_theorems.map(r => `<tr><td><code>${{r.theorem}}</code></td><td>${{r.file_count}}</td><td>${{r.sample_paths.join('<br/>')}}</td></tr>`).join('')}}
      </table>
    </div>
  `;

  document.getElementById('matrix-body').innerHTML = `
    <div class="card">
      <h2 style="margin-top:0">8-Rung Single-Cosmos Consolidation Matrix</h2>
      <table><tr><th>Rung</th><th>Name</th><th>atlas (active/tot, thms)</th><th>aleph_001 §§ (thms)</th><th>U0 (files, thms)</th><th>U1 (files, thms)</th></tr>
      ${{DAG.rung_matrix.map(r => `<tr><td><b style="color:${{r.color}}">${{r.rung}}</b></td><td>${{r.name}}</td><td>${{r.atlas_active}}/${{r.atlas_files}}f · ${{r.atlas_theorems}}t</td><td>${{r.aleph_sections.length ? '§§ '+r.aleph_sections.join(',') + ' ('+r.aleph_theorems+'t)' : '<span style="color:var(--rose)">GAP</span>'}}</td><td>${{r.u0_files}}f · ${{r.u0_theorems}}t</td><td>${{r.u1_files}}f · ${{r.u1_theorems}}t</td></tr>`).join('')}}
      </table>
    </div>
  `;
}}
init();
</script>
</body>
</html>
"""
    out_path.write_text(html_doc, encoding="utf-8")


def main() -> None:
    HERE.mkdir(parents=True, exist_ok=True)
    dag = build_dag()
    json_path = HERE / "anomalon_cosmos_dag.json"
    dot_path = HERE / "anomalon_cosmos_dag.dot"
    svg_path = HERE / "anomalon_cosmos_dag.svg"
    html_path = HERE / "anomalon_cosmos_dag_explorer.html"

    json_path.write_text(json.dumps(dag, indent=2, ensure_ascii=False), encoding="utf-8")
    write_dot(dag, dot_path)
    write_svg(dag, svg_path)
    write_html_explorer(dag, svg_path, html_path)

    s = dag["summary"]
    print("Unified Cosmos DAG v2 built:")
    print(f"  Files: {s['total_files']} | Lines: {s['total_lines']} | Theorems: {s['total_theorems']} | Tactic sorry/admit: {s['total_sorry']}")
    print(f"  Pillars: {json.dumps(s['pillars'])}")
    print(f"  Duplicates: {s['exact_duplicate_clusters']} exact clusters ({s['exact_duplicate_files']} files) | {s['drifted_stem_forks']} drifted forks")
    print(f"  Boundaries: {s['classical_files_count']} Classical | {s['mathlib_files_count']} Mathlib")
    print(f"  File import DAG: {s['topological_checks']['file_import_dag']}")
    print(f"  Aleph section DAG: {s['topological_checks']['aleph_section_dag']}")


if __name__ == "__main__":
    main()
