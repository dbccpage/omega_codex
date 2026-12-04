#!/usr/bin/env python3
"""Live census of computation DAG nodes and Lean 4 verification receipts.

Zero floats, zero true division, Python 3.12 standard library only.
Inspects `dag/derivation_dag.json`, `dag/derivations/` Lean receipts,
and `fm/lean/Math/Computation/*.lean` to emit deterministic JSON census output.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
from typing import Any

PACKAGE_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = PACKAGE_DIR.parents[3]
DEFAULT_OUTPUT_PATH = PACKAGE_DIR.joinpath("docs", "evidence", "dag_computation_census.json")
CURRENT_COMPUTATION = "fm/lean/Math/Computation/"
RECORDED_COMPUTATION = "lean4/Computation/"
COMPUTATION_SOURCE_PREFIXES = (RECORDED_COMPUTATION, "fm/lean/math/Computation/", CURRENT_COMPUTATION)

ALLOWED_CORE_AXIOMS = frozenset({"propext", "Quot.sound"})
OTHER_COMPUTATION_RECEIPT_RELPATHS = (
    ("dag", "derivations", "08_spine", "evidence", "lean_receipts", "computation_reach_certificate_verification.json"),
    ("dag", "derivations", "09_information", "evidence", "lean_receipts", "computation_source_coding_verification.json"),
    ("dag", "derivations", "integration", "evidence", "lean_receipts", "computation_separated_words_state_bound_verification.json"),
    ("dag", "derivations", "integration", "evidence", "lean_receipts", "computation_sorting_network_obstructions_verification.json"),
)


def load_json(path: Path) -> dict[str, Any]:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM present in {path}")
    data = json.loads(raw.decode("utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path}")
    return data


def rel_posix(path: Path, repo_root: Path) -> str:
    return path.relative_to(repo_root).as_posix()


def tally_core_receipt(path: Path, repo_root: Path) -> dict[str, Any]:
    data = load_json(path)
    verified = bool(data.get("verified") is True)
    deps = data.get("dependencies", {})
    if not isinstance(deps, dict):
        raise ValueError(f"Invalid dependencies map in {path}")
    theorems_checked = int(data.get("theorems_checked", len(deps)))
    if theorems_checked != len(deps):
        raise ValueError(
            f"theorems_checked ({theorems_checked}) != len(dependencies) ({len(deps)}) in {path}"
        )

    zero_axiom = 0
    axiom_counts: dict[str, int] = {}
    disallowed: set[str] = set()
    for axioms in deps.values():
        if not isinstance(axioms, list):
            raise ValueError(f"Invalid axiom list in {path}")
        if len(axioms) == 0:
            zero_axiom += 1
        for ax in axioms:
            ax_str = str(ax)
            axiom_counts[ax_str] = axiom_counts.get(ax_str, 0) + 1
            if ax_str not in ALLOWED_CORE_AXIOMS:
                disallowed.add(ax_str)

    source = str(data.get("source", ""))
    return {
        "axiom_counts": dict(sorted(axiom_counts.items())),
        "disallowed_axioms": sorted(disallowed),
        "receipt_path": rel_posix(path, repo_root),
        "source": source,
        "theorems_checked": theorems_checked,
        "toolchain": str(data.get("toolchain", "")),
        "verified": verified,
        "zero_axiom_theorems": zero_axiom,
    }


def summarize_core_group(paths: list[Path], repo_root: Path) -> dict[str, Any]:
    # Match the case-insensitive path order used in the sealed census.
    names = [(rel_posix(path, repo_root), path) for path in paths]
    names.sort(key=lambda entry: (entry[0].casefold(), entry[0]))
    entries = [tally_core_receipt(path, repo_root) for _, path in names]
    axiom_totals: dict[str, int] = {}
    disallowed_all: set[str] = set()
    total_theorems = 0
    total_zero = 0
    all_verified = True
    for entry in entries:
        total_theorems += entry["theorems_checked"]
        total_zero += entry["zero_axiom_theorems"]
        if not entry["verified"]:
            all_verified = False
        for ax, count in entry["axiom_counts"].items():
            axiom_totals[ax] = axiom_totals.get(ax, 0) + count
        for ax in entry["disallowed_axioms"]:
            disallowed_all.add(ax)

    return {
        "all_verified": all_verified,
        "axiom_counts": dict(sorted(axiom_totals.items())),
        "disallowed_axioms": sorted(disallowed_all),
        "modules": entries,
        "receipt_count": len(entries),
        "total_theorems": total_theorems,
        "zero_axiom_theorems": total_zero,
    }


def tally_external_host_receipt(path: Path, repo_root: Path) -> dict[str, Any]:
    data = load_json(path)
    modules_raw = data.get("modules", {})
    if not isinstance(modules_raw, dict):
        raise ValueError(f"Expected modules object in {path}")

    module_summaries: list[dict[str, Any]] = []
    total_theorems = 0
    zero_axiom = 0
    classical_choice_count = 0
    for mod_name in sorted(modules_raw.keys()):
        mod_obj = modules_raw[mod_name]
        thm_deps = mod_obj.get("theorem_dependencies", {})
        if not isinstance(thm_deps, dict):
            raise ValueError(f"Invalid theorem_dependencies for {mod_name} in {path}")
        mod_total = len(thm_deps)
        mod_zero = 0
        mod_choice = 0
        for axs in thm_deps.values():
            ax_list = [str(a) for a in axs]
            if len(ax_list) == 0:
                mod_zero += 1
            if "Classical.choice" in ax_list:
                mod_choice += 1
        total_theorems += mod_total
        zero_axiom += mod_zero
        classical_choice_count += mod_choice
        module_summaries.append(
            {
                "classical_choice_theorems": mod_choice,
                "module": mod_name,
                "source": str(mod_obj.get("file", "")),
                "theorems_checked": mod_total,
                "zero_axiom_theorems": mod_zero,
            }
        )

    return {
        "classical_choice_theorems": classical_choice_count,
        "lean_version": str(data.get("lean", "")),
        "mathlib_commit": str(data.get("mathlib_commit", "")),
        "module_count": len(module_summaries),
        "modules": module_summaries,
        "receipt_path": rel_posix(path, repo_root),
        "total_theorems": total_theorems,
        "zero_axiom_theorems": zero_axiom,
    }


def count_dict(items: list[str]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for item in items:
        counts[item] = counts.get(item, 0) + 1
    return dict(sorted(counts.items()))


def extract_node_snapshot(
    node: dict[str, Any],
    in_counts: dict[str, int],
    out_counts: dict[str, int],
) -> dict[str, Any]:
    artifacts = node.get("artifacts", {})
    if not isinstance(artifacts, dict):
        artifacts = {}
    nid = str(node["id"])
    holds_on = [str(t) for t in node.get("holds_on", [])]
    defines_terms = [str(t) for t in node.get("defines_terms", [])]
    lean_theorems = artifacts.get("lean_theorems", [])
    return {
        "bucket": str(node.get("bucket", "")),
        "code": str(node.get("code", "")),
        "defines_terms": sorted(defines_terms),
        "holds_on": holds_on,
        "id": nid,
        "in_edges": in_counts.get(nid, 0),
        "layer": str(node.get("layer", "")),
        "lean_file": str(artifacts.get("lean_file", "")),
        "lean_module": str(artifacts.get("lean_module", "")),
        "lean_theorems_count": len(lean_theorems) if isinstance(lean_theorems, list) else 0,
        "out_edges": out_counts.get(nid, 0),
        "receipt_json": str(artifacts.get("receipt_json", "")),
        "status_detail": str(node.get("status_detail", "")),
    }


def numeric_id_key(nid: str) -> tuple[str, int, str]:
    m = re.match(r"^([A-Z]+)-(\d+)(.*)$", nid)
    if m:
        return (m.group(1), int(m.group(2)), m.group(3))
    return (nid, 0, "")


def summarize_dag(dag: dict[str, Any]) -> dict[str, Any]:
    nodes = dag.get("nodes", [])
    edges = dag.get("edges", [])
    lean_inv = dag.get("lean_inventory", [])
    terms_catalog = dag.get("terms_catalog", {})

    in_counts: dict[str, int] = {}
    out_counts: dict[str, int] = {}
    edge_kinds: list[str] = []
    for edge in edges:
        src = str(edge.get("from", ""))
        dst = str(edge.get("to", ""))
        out_counts[src] = out_counts.get(src, 0) + 1
        in_counts[dst] = in_counts.get(dst, 0) + 1
        edge_kinds.append(str(edge.get("kind", "")))

    by_id: dict[str, dict[str, Any]] = {str(n["id"]): n for n in nodes}

    layer9_nodes = sorted(
        (n for n in nodes if n.get("layer") == "9_COMPUTATION_AND_COMPLEXITY"),
        key=lambda n: numeric_id_key(str(n["id"])),
    )

    def collect_existing(ids: list[str]) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for nid in ids:
            if nid in by_id:
                out.append(extract_node_snapshot(by_id[nid], in_counts, out_counts))
        return out

    owe_51_to_63 = collect_existing([f"OWE-{i}" for i in range(51, 64)])
    owe_4264_and_10900 = collect_existing(["OWE-4264", "OWE-10900"])
    img_targets = collect_existing(["IMG-02", "IMG-09", "IMG-10"])
    foundation_anchors = collect_existing(["DER-01", "DER-89"])
    core_182_194 = collect_existing([f"DER-{i}" for i in range(182, 195)])
    coding_reach = collect_existing(["DER-501", "DER-502", "DER-700", "DER-701", "DER-702", "DER-703"])

    spine_14100_14901_ids = sorted(
        (
            nid
            for nid in by_id
            if re.match(r"^DER-14\d{3}$", nid) and 14100 <= int(nid.split("-")[1]) <= 14901
        ),
        key=numeric_id_key,
    )
    spine_14100_14901 = collect_existing(spine_14100_14901_ids)
    oblig_16200_16239 = collect_existing([f"DER-{i}" for i in range(16200, 16240)])
    wde_44977_44989 = collect_existing([f"DER-{i}" for i in range(44977, 44990)])

    present_9800 = [f"DER-{i}" for i in range(9800, 9825) if f"DER-{i}" in by_id]
    absent_9800 = [f"DER-{i}" for i in range(9800, 9825) if f"DER-{i}" not in by_id]
    quantum_9800_9824 = collect_existing(present_9800)

    lean_inv_theorems = sum(int(entry.get("theorems_checked", 0)) for entry in lean_inv)

    return {
        "dag_summary": {
            "bucket_counts": count_dict([str(n.get("bucket", "")) for n in nodes]),
            "edge_kind_counts": count_dict(edge_kinds),
            "layer_counts": count_dict([str(n.get("layer", "")) for n in nodes]),
            "lean_inventory_modules": len(lean_inv),
            "lean_inventory_theorems": lean_inv_theorems,
            "schema_version": str(dag.get("schema_version", "")),
            "status_detail_counts": count_dict([str(n.get("status_detail", "")) for n in nodes]),
            "terms_catalog_count": len(terms_catalog) if isinstance(terms_catalog, dict) else 0,
            "total_edges": len(edges),
            "total_nodes": len(nodes),
        },
        "layer_9_computation_and_complexity": {
            "bucket_counts": count_dict([str(n.get("bucket", "")) for n in layer9_nodes]),
            "count": len(layer9_nodes),
            "node_ids": [str(n["id"]) for n in layer9_nodes],
            "nodes": [extract_node_snapshot(n, in_counts, out_counts) for n in layer9_nodes],
            "status_detail_counts": count_dict([str(n.get("status_detail", "")) for n in layer9_nodes]),
        },
        "target_node_groups": {
            "core_computation_182_to_194": {
                "count": len(core_182_194),
                "nodes": core_182_194,
            },
            "foundation_anchors": {
                "count": len(foundation_anchors),
                "nodes": foundation_anchors,
            },
            "img_targets": {
                "count": len(img_targets),
                "nodes": img_targets,
            },
            "obligation_discharges_16200_to_16239": {
                "count": len(oblig_16200_16239),
                "nodes": oblig_16200_16239,
            },
            "owe_4264_and_10900": {
                "count": len(owe_4264_and_10900),
                "nodes": owe_4264_and_10900,
            },
            "owe_51_to_63": {
                "count": len(owe_51_to_63),
                "nodes": owe_51_to_63,
            },
            "quantum_phases_9800_to_9824": {
                "absent_ids": absent_9800,
                "count": len(quantum_9800_9824),
                "nodes": quantum_9800_9824,
            },
            "source_coding_and_reach_501_502_700_703": {
                "count": len(coding_reach),
                "nodes": coding_reach,
            },
            "spine_14100_to_14901": {
                "count": len(spine_14100_14901),
                "nodes": spine_14100_14901,
            },
            "wde_44977_to_44989": {
                "count": len(wde_44977_44989),
                "nodes": wde_44977_44989,
            },
        },
    }


def build_receipt(repo_root: Path = REPO_ROOT, *, schema_version: str = "2.0.0") -> dict[str, Any]:
    if schema_version not in {"1.0.0", "2.0.0"}:
        raise ValueError(f"Unsupported computation census schema {schema_version!r}")
    dag_path = repo_root.joinpath("dag", "derivation_dag.json")
    dag_data = load_json(dag_path)
    dag_part = summarize_dag(dag_data)

    r29_dir = repo_root.joinpath("dag", "derivations", "29_computation", "evidence", "lean_receipts")
    r29_paths = sorted(p for p in r29_dir.glob("*.json") if ".compat-" not in p.name)
    r29_summary = summarize_core_group(r29_paths, repo_root)

    r08_dir = repo_root.joinpath("dag", "derivations", "08_spine", "obligation_derivations", "evidence")
    r08_all = sorted(r08_dir.glob("*.json"))
    r08_ext_path = r08_dir.joinpath("external_host_verification.json")
    r08_core_paths = [p for p in r08_all if p.name != "external_host_verification.json" and ".compat-" not in p.name]
    r08_core_summary = summarize_core_group(r08_core_paths, repo_root)

    comp_08_modules = [
        m for m in r08_core_summary["modules"] if m["source"].startswith(COMPUTATION_SOURCE_PREFIXES)
    ]
    non_comp_08_modules = [
        m for m in r08_core_summary["modules"] if not m["source"].startswith(COMPUTATION_SOURCE_PREFIXES)
    ]
    r08_core_summary["computation_receipt_count"] = len(comp_08_modules)
    r08_core_summary["computation_theorems"] = sum(m["theorems_checked"] for m in comp_08_modules)
    r08_core_summary["non_computation_receipt_count"] = len(non_comp_08_modules)
    r08_core_summary["non_computation_theorems"] = sum(m["theorems_checked"] for m in non_comp_08_modules)

    r08_ext_summary = tally_external_host_receipt(r08_ext_path, repo_root)

    other_comp_paths = [repo_root.joinpath(*parts) for parts in OTHER_COMPUTATION_RECEIPT_RELPATHS]
    other_comp_summary = summarize_core_group(other_comp_paths, repo_root)

    bp_root = repo_root.joinpath("dag", "derivations", "10_finite_qm_core", "booked_phase_registered")
    bp_paths = sorted(bp_root.glob("*/evidence/lean.json"))
    bp_summary = summarize_core_group(bp_paths, repo_root)

    cp_root = repo_root.joinpath("dag", "derivations", "10_finite_qm_core", "cheap_phases")
    cp_paths = sorted(cp_root.glob("*/evidence/lean.json"))
    cp_summary = summarize_core_group(cp_paths, repo_root)

    lean_comp_dir = repo_root.joinpath(CURRENT_COMPUTATION)
    lean_comp_files = sorted(rel_posix(p, repo_root) for p in lean_comp_dir.glob("*.lean"))
    moves = load_json(repo_root.joinpath("dag", "derivations", "lean_receipt_relocations.json"))

    sources_in_29 = {m["source"] for m in r29_summary["modules"]}
    sources_in_08 = {m["source"] for m in comp_08_modules}
    sources_in_other = {m["source"] for m in other_comp_summary["modules"]}
    covered_sources = {moves.get(p, p) for p in sources_in_29 | sources_in_08 | sources_in_other}
    without_receipt = sorted(f for f in lean_comp_files if f not in covered_sources)
    directory = CURRENT_COMPUTATION
    if schema_version == "1.0.0":
        directory = RECORDED_COMPUTATION
        without_receipt = [directory + p.removeprefix(CURRENT_COMPUTATION) for p in without_receipt]

    comp_receipt_modules = len(sources_in_29) + len(sources_in_08) + len(sources_in_other)
    comp_receipt_theorems = (
        r29_summary["total_theorems"]
        + r08_core_summary["computation_theorems"]
        + other_comp_summary["total_theorems"]
    )
    registered_modules = comp_receipt_modules + bp_summary["receipt_count"] + cp_summary["receipt_count"]
    registered_theorems = comp_receipt_theorems + bp_summary["total_theorems"] + cp_summary["total_theorems"]

    if not (r29_summary["all_verified"] and not r29_summary["disallowed_axioms"]):
        raise AssertionError
    if not (r08_core_summary["all_verified"] and not r08_core_summary["disallowed_axioms"]):
        raise AssertionError
    if not (other_comp_summary["all_verified"] and not other_comp_summary["disallowed_axioms"]):
        raise AssertionError
    if not (bp_summary["all_verified"] and not bp_summary["disallowed_axioms"]):
        raise AssertionError
    if not (cp_summary["all_verified"] and not cp_summary["disallowed_axioms"]):
        raise AssertionError
    if r08_ext_summary["classical_choice_theorems"] != 22:
        raise AssertionError

    return {
        "authority_effect": "None",
        "dag_summary": dag_part["dag_summary"],
        "layer_9_computation_and_complexity": dag_part["layer_9_computation_and_complexity"],
        "lean_receipts_census": {
            "booked_phase": bp_summary,
            "cheap_phases": cp_summary,
            "combined_computation_quantum_totals": {
                "computation_receipt_modules": comp_receipt_modules,
                "computation_receipt_theorems": comp_receipt_theorems,
                "registered_modules": registered_modules,
                "total_theorems": registered_theorems,
            },
            "computation_29": r29_summary,
            "other_computation_receipts": other_comp_summary,
            "spine_08_core": r08_core_summary,
            "spine_08_external_host": r08_ext_summary,
        },
        "lean_source_directories": {
            "lean4_BookedPhase": {
                "receipt_module_count": bp_summary["receipt_count"],
                "sources": [m["source"] for m in bp_summary["modules"]],
            },
            "lean4_CheapPhases": {
                "receipt_module_count": cp_summary["receipt_count"],
                "sources": [m["source"] for m in cp_summary["modules"]],
            },
            "lean4_Computation": {
                **({"directory": directory} if schema_version != "1.0.0" else {}),
                "lean_file_count": len(lean_comp_files),
                "with_receipt_elsewhere": len(sources_in_other),
                "with_receipt_in_08_spine": len(sources_in_08),
                "with_receipt_in_29_computation": len(sources_in_29),
                "without_dag_receipt": len(without_receipt),
                "without_dag_receipt_files": without_receipt,
            },
        },
        "module": "dag_computation_census",
        "schema_version": schema_version,
        "scope_fence": {
            "does_not_support": "Re-running Lean kernel elaboration or Rust test suites; reports committed DAG and receipt JSON metadata only.",
            "narrowest_claim": "Tallies node counts, edge counts, status distributions, and committed Lean receipt totals across dag/derivation_dag.json and dag/derivations/.",
            "supports": "Exact inventory of registered computation/quantum Lean modules, OWE/IMG/DER target node states, and axiom usage counts.",
        },
        "target_node_groups": dag_part["target_node_groups"],
        "terms": [
            f"Reads committed dag/derivation_dag.json, dag/derivations/ receipts, and {directory}*.lean relative to REPO_ROOT.",
            "Zero floats and zero wall-clock metadata; deterministic UTF-8 JSON.",
        ],
        "zero_float_mode": True,
    }


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Emit deterministic DAG computation census JSON.")
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT_PATH, help="Output receipt. The archived default retains its v1 source labels. A new path receives the current edition.")
    parser.add_argument("--stdout", action="store_true", help="Print the current census with paths that open in this checkout.")
    parser.add_argument("--check", action="store_true", help="Regenerate the stored schema and compare the complete receipt byte-for-byte.")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.stdout:
        sys.stdout.buffer.write(render_json(build_receipt()).encode("utf-8"))
        sys.stdout.buffer.flush()
        return 0
    out_path: Path = args.output
    if args.check and not out_path.is_file():
        sys.stderr.write(f"Missing receipt for --check: {out_path}\n")
        return 1
    version = "2.0.0"
    if out_path.resolve() == DEFAULT_OUTPUT_PATH.resolve():
        version = "1.0.0"
    elif args.check:
        try:
            version = load_json(out_path)["schema_version"]
            if version not in ("1.0.0", "2.0.0"):
                raise ValueError(f"unknown schema version {version!r}")
        except (ValueError, TypeError, KeyError) as exc:
            sys.stderr.write(f"Invalid census receipt at {out_path}: {exc}\n")
            return 1
    rendered = render_json(build_receipt(schema_version=version))
    if args.check:
        existing = out_path.read_bytes()
        expected = rendered.encode("utf-8")
        if existing != expected:
            sys.stderr.write(f"Receipt byte mismatch at {out_path}\n")
            return 1
        return 0
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
