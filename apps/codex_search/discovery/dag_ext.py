"""Extended Aleph DAG (`aleph_declaration_dag_v1`) with declaration-level edges,
joint-premise inference hyperedges, provenance separation, and six graph views.

Preserves ``fm/lean/Aleph/Education/aleph_dag.json`` as the generated module-level
Education view. Separates generated dependency facts from proposed semantic links.
Permits legitimate cycles (e.g. mutual translations and equivalences).
"""

from __future__ import annotations

import argparse
import collections
import json
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from apps.codex_search.discovery.fingerprints import (
    compute_fingerprints,
    find_comparison_obligations,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
EDUCATION_DAG_PATH = REPO_ROOT / "fm" / "lean" / "Aleph" / "Education" / "aleph_dag.json"
PILOT_DECLS_PATH = REPO_ROOT / "apps" / "codex_search" / "state" / "aleph_declarations_pilot.jsonl"
DEFAULT_OUT = REPO_ROOT / "apps" / "codex_search" / "state" / "aleph_declaration_dag_v1.json"
DEFAULT_RECEIPT = Path(__file__).resolve().parent / "receipts" / "extended_dag_receipt.json"

EDGE_KINDS = (
    "MODULE_IMPORT",
    "STATEMENT_DEPENDENCY",
    "PROOF_DEPENDENCY",
    "DEFINITION_DEPENDENCY",
    "REQUIRES_TERM",
    "SUPPLIES_TERM",
    "PROVES",
    "SPECIALIZES",
    "GENERALIZES",
    "TRANSLATES_TO",
    "PRESERVES",
    "FORGETS",
    "OBSTRUCTS",
    "REFUTES",
    "CERTIFIES",
    "INTERPRETS",
)

GENERATED_FACT_KINDS = frozenset(
    {
        "MODULE_IMPORT",
        "STATEMENT_DEPENDENCY",
        "PROOF_DEPENDENCY",
        "DEFINITION_DEPENDENCY",
        "REQUIRES_TERM",
        "SUPPLIES_TERM",
        "PROVES",
        "CERTIFIES",
    }
)

PROPOSED_SEMANTIC_KINDS = frozenset(
    {
        "SPECIALIZES",
        "GENERALIZES",
        "TRANSLATES_TO",
        "PRESERVES",
        "FORGETS",
        "OBSTRUCTS",
        "REFUTES",
        "INTERPRETS",
    }
)

GRAPH_VIEWS: dict[str, frozenset[str]] = {
    "compilation": frozenset({"MODULE_IMPORT"}),
    "declarations": frozenset(
        {"MODULE_IMPORT", "STATEMENT_DEPENDENCY", "PROOF_DEPENDENCY", "DEFINITION_DEPENDENCY", "PROVES"}
    ),
    "mathematics": frozenset(
        {
            "STATEMENT_DEPENDENCY",
            "PROOF_DEPENDENCY",
            "DEFINITION_DEPENDENCY",
            "REQUIRES_TERM",
            "SUPPLIES_TERM",
            "PROVES",
            "SPECIALIZES",
            "GENERALIZES",
            "TRANSLATES_TO",
            "PRESERVES",
            "FORGETS",
            "OBSTRUCTS",
            "REFUTES",
        }
    ),
    "ir_contracts": frozenset(
        {"REQUIRES_TERM", "SUPPLIES_TERM", "PRESERVES", "FORGETS", "TRANSLATES_TO", "CERTIFIES"}
    ),
    "research_obligations": frozenset(
        {"REQUIRES_TERM", "SUPPLIES_TERM", "OBSTRUCTS", "REFUTES", "SPECIALIZES", "GENERALIZES"}
    ),
    "scientific_interpretations": frozenset({"INTERPRETS", "REQUIRES_TERM", "SUPPLIES_TERM", "OBSTRUCTS"}),
}


def _git_head() -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def validate_edge(edge: dict[str, Any]) -> None:
    kind = edge.get("kind")
    if kind not in EDGE_KINDS:
        raise ValueError(f"Unsupported edge kind: {kind!r}")
    prov = edge.get("provenance_class")
    if prov not in {"generated_fact", "proposed_semantic"}:
        raise ValueError(f"Invalid provenance_class: {prov!r}")
    if kind in GENERATED_FACT_KINDS and prov != "generated_fact":
        raise ValueError(f"Edge kind {kind} must have provenance_class='generated_fact'")
    if kind in PROPOSED_SEMANTIC_KINDS and prov not in {"proposed_semantic", "generated_fact"}:
        raise ValueError(f"Edge kind {kind} has invalid provenance_class={prov!r}")


def filter_graph_view(dag: dict[str, Any], view_name: str) -> dict[str, Any]:
    """Return a filtered view of the extended DAG without altering the stored graph."""
    if view_name not in GRAPH_VIEWS:
        raise ValueError(f"Unknown graph view {view_name!r}; expected one of {sorted(GRAPH_VIEWS)}")
    allowed = GRAPH_VIEWS[view_name]
    edges = [e for e in dag.get("edges", []) if e.get("kind") in allowed]
    inferences = [
        inf for inf in dag.get("inference_nodes", []) if inf.get("view") == view_name or view_name in inf.get("views", [])
    ]
    return {
        "view": view_name,
        "allowed_edge_kinds": sorted(allowed),
        "edges": edges,
        "inference_nodes": inferences,
    }


def _make_edge(
    src: str,
    dst: str,
    kind: str,
    *,
    provenance_class: str,
    evidence: str,
    authority_effect: str = "None",
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    edge: dict[str, Any] = {
        "src": src,
        "dst": dst,
        "kind": kind,
        "provenance_class": provenance_class,
        "authority_effect": authority_effect,
        "evidence": evidence,
    }
    if extra:
        edge.update(extra)
    validate_edge(edge)
    return edge


def _make_inference_node(
    node_id: str,
    premises: list[str],
    conclusion: str,
    *,
    views: list[str],
    rule_description: str,
    provenance_class: str = "generated_fact",
) -> dict[str, Any]:
    """Explicit conjunctive hyperedge: all `premises` are jointly required for `conclusion`."""
    if len(premises) < 2:
        raise ValueError("Conjunctive InferenceNode requires at least two premises")
    return {
        "id": node_id,
        "joint_requirement": True,
        "premises": premises,
        "conclusion": conclusion,
        "provenance_class": provenance_class,
        "authority_effect": "None",
        "views": views,
        "rule_description": rule_description,
    }


def build_extended_dag(
    *,
    pilot_decls_path: Path = PILOT_DECLS_PATH,
    education_dag_path: Path = EDUCATION_DAG_PATH,
    out_path: Path = DEFAULT_OUT,
    receipt_path: Path = DEFAULT_RECEIPT,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    revision = _git_head()

    # Read Education DAG strictly read-only to preserve it as the module-level baseline.
    edu_summary: dict[str, Any] = {}
    edu_edges: list[dict[str, Any]] = []
    if education_dag_path.is_file():
        edu = json.loads(education_dag_path.read_text(encoding="utf-8"))
        edu_summary = edu.get("summary", {})
        edges_obj = edu.get("edges") or {}
        formal_list = edges_obj.get("formal_import", []) if isinstance(edges_obj, dict) else edges_obj
        for e in formal_list:
            if isinstance(e, dict) and e.get("from") and e.get("to"):
                edu_edges.append(
                    _make_edge(
                        f"mod:{e['from']}",
                        f"mod:{e['to']}",
                        "MODULE_IMPORT",
                        provenance_class="generated_fact",
                        evidence="fm/lean/Aleph/Education/aleph_dag.json",
                    )
                )

    raw_records: list[dict[str, Any]] = []
    if pilot_decls_path.is_file():
        with pilot_decls_path.open("r", encoding="utf-8") as fh:
            for line in fh:
                if line.strip():
                    raw_records.append(json.loads(line))

    # Deduplicate by (extraction_mode, module, fqn) while keeping both elaborated & source_parsed distinct if needed.
    decl_nodes: list[dict[str, Any]] = []
    fingerprinted: list[dict[str, Any]] = []
    edges: list[dict[str, Any]] = list(edu_edges)
    seen_edge_keys: set[tuple[str, str, str]] = {(e["src"], e["dst"], e["kind"]) for e in edges}

    def _add_edge(edge: dict[str, Any]) -> None:
        key = (edge["src"], edge["dst"], edge["kind"])
        if key not in seen_edge_keys:
            seen_edge_keys.add(key)
            edges.append(edge)

    known_fqns = {r["fqn"] for r in raw_records}

    for rec in raw_records:
        fp = compute_fingerprints(rec, repo="omega_codex", revision=revision)
        enriched = {**rec, "fingerprints": fp}
        fingerprinted.append(enriched)
        node_id = f"decl:{rec['extraction_mode']}:{rec['module']}:{rec['fqn']}"
        decl_nodes.append(
            {
                "id": node_id,
                "fqn": rec["fqn"],
                "module": rec["module"],
                "kind": rec["kind"],
                "extraction_mode": rec["extraction_mode"],
                "kernel_verified": bool(rec.get("kernel_verified", False)),
                "declaration_identity": fp["declaration_identity"],
                "alpha_normalized_type_hash": fp["alpha_normalized_type_hash"],
                "structural_pattern_hash": fp["structural_pattern_hash"],
                "embedding_text_hash": fp["embedding_text_hash"],
                "structural_tags": fp["structural_tags"],
            }
        )

        # Generated dependency facts from elaborated/source metadata.
        for dep in rec.get("statement_deps") or []:
            if dep in known_fqns and dep != rec["fqn"]:
                _add_edge(
                    _make_edge(
                        f"fqn:{dep}",
                        f"fqn:{rec['fqn']}",
                        "STATEMENT_DEPENDENCY",
                        provenance_class="generated_fact",
                        evidence=f"elaborated:{rec['module']}",
                    )
                )
        for dep in rec.get("proof_deps") or []:
            if dep in known_fqns and dep != rec["fqn"]:
                kind = "DEFINITION_DEPENDENCY" if rec["kind"] in {"def", "abbrev"} else "PROOF_DEPENDENCY"
                _add_edge(
                    _make_edge(
                        f"fqn:{dep}",
                        f"fqn:{rec['fqn']}",
                        kind,
                        provenance_class="generated_fact",
                        evidence=f"elaborated:{rec['module']}",
                    )
                )

    # Explicit structural & semantic edges connecting Discovery proofs, Obstruction, Quotient, LLR, and BQNF.
    curated_semantic_edges = [
        _make_edge(
            "fqn:Aleph.Obstruction.O",
            "fqn:Aleph.Discovery.ObservationalAdequacy.O",
            "TRANSLATES_TO",
            provenance_class="proposed_semantic",
            evidence="Equivalent witnessed functional obstruction definition across modules",
        ),
        _make_edge(
            "fqn:Aleph.Discovery.ObservationalAdequacy.O",
            "fqn:Aleph.Obstruction.O",
            "TRANSLATES_TO",
            provenance_class="proposed_semantic",
            evidence="Inverse translation back to Aleph.Obstruction.O (legitimate equivalence cycle)",
        ),
        _make_edge(
            "fqn:Aleph.Discovery.ObservationalAdequacy.ex_depth0_obstruction",
            "fqn:Aleph.Discovery.ObservationalAdequacy.ex_depth0_not_induced",
            "OBSTRUCTS",
            provenance_class="generated_fact",
            evidence="Aleph/Discovery/ObservationalAdequacy.lean",
        ),
        _make_edge(
            "fqn:Aleph.Discovery.PartitionAppendObstruction.partition_append_obstruction",
            "fqn:Aleph.Discovery.PartitionAppendObstruction.no_partition_only_append_decoder",
            "OBSTRUCTS",
            provenance_class="generated_fact",
            evidence="Aleph/Discovery/PartitionAppendObstruction.lean",
        ),
        _make_edge(
            "fqn:Aleph.FiniteReport.IR.combine_normalizeColumn",
            "ir:LLR",
            "CERTIFIES",
            provenance_class="generated_fact",
            evidence="PR #1254 Aleph/0.8.1.0.7.LastLiteralAppend.lean",
        ),
        _make_edge(
            "ir:LLR",
            "ir:PartitionOnlyWord",
            "FORGETS",
            provenance_class="proposed_semantic",
            evidence="Forgetting ordered literal dictionary yields partition-only word K(w)",
        ),
        _make_edge(
            "ir:LLR",
            "ir:BQNF",
            "TRANSLATES_TO",
            provenance_class="proposed_semantic",
            evidence="Candidate shared boundary-quotient vs last-literal exactness bridge (unverified)",
        ),
        _make_edge(
            "fqn:Aleph.Discovery.ObservationalAdequacy.stabilization_implies_adequate",
            "sci:deterministic_state_minimization",
            "INTERPRETS",
            provenance_class="proposed_semantic",
            evidence="Finite deterministic Moore/automaton bisimulation quotient interpretation",
        ),
        _make_edge(
            "fqn:Aleph.QuotientDescent.factors_iff_class_constant",
            "fqn:Aleph.Discovery.ObservationalAdequacy.induced_iff_factors",
            "SPECIALIZES",
            provenance_class="proposed_semantic",
            evidence="Quotient constancy specialized to N = pi o T transition demand",
        ),
        _make_edge(
            "term:finite_carrier_and_deterministic_T",
            "fqn:Aleph.Discovery.ObservationalAdequacy.stabilization_all_steps",
            "SUPPLIES_TERM",
            provenance_class="generated_fact",
            evidence="Declared Terms header of ObservationalAdequacy.lean",
        ),
        _make_edge(
            "fqn:Aleph.Discovery.ObservationalAdequacy.coarsest_adequate_refinement",
            "term:refinement_and_T_adequacy",
            "REQUIRES_TERM",
            provenance_class="generated_fact",
            evidence="Explicit hypotheses href and hadeq of coarsest_adequate_refinement",
        ),
        _make_edge(
            "fqn:Aleph.Obstruction.O_blocks_factors",
            "fqn:Aleph.Discovery.ObservationalAdequacy.obstruction_blocks_induced",
            "GENERALIZES",
            provenance_class="proposed_semantic",
            evidence="General obstruction blocks any demand factorization; specialized to pi o T",
        ),
        _make_edge(
            "fqn:Aleph.Discovery.ObservationalAdequacy.piN_refines_base",
            "ir:ObservationalRefinement",
            "PRESERVES",
            provenance_class="proposed_semantic",
            evidence="Refinement chain preserves base observation kernel",
        ),
        _make_edge(
            "fqn:Aleph.Discovery.PartitionAppendObstruction.K_prepend_ne",
            "hyp:partition_only_append_congruence",
            "REFUTES",
            provenance_class="generated_fact",
            evidence="Concrete counterexample K([7])=K([8]) with K([7,7])!=K([7,8])",
        ),
    ]
    for ce in curated_semantic_edges:
        _add_edge(ce)

    # Conjunctive InferenceNodes (hyperedges): require ALL premises jointly.
    inference_nodes = [
        _make_inference_node(
            "INF-001",
            premises=[
                "hyp:refines_base(rho, pi)",
                "hyp:T_adequate(rho, T)",
            ],
            conclusion="fqn:Aleph.Discovery.ObservationalAdequacy.coarsest_adequate_refinement",
            views=["mathematics", "research_obligations"],
            rule_description=(
                "Both refinement of pi AND T-adequacy are jointly required; neither alone implies "
                "refinement of every pi_n."
            ),
        ),
        _make_inference_node(
            "INF-002",
            premises=[
                "hyp:LLR.Structural(a)",
                "hyp:LLR.Structural(b)",
            ],
            conclusion="fqn:Aleph.FiniteReport.IR.combine_reconstructs",
            views=["mathematics", "ir_contracts"],
            rule_description="Structural validity of BOTH left and right LLR certificates is required for combine_reconstructs.",
        ),
        _make_inference_node(
            "INF-003",
            premises=[
                "hyp:pi_a_eq_pi_b",
                "hyp:need_a_ne_need_b",
            ],
            conclusion="fqn:Aleph.Obstruction.O_blocks_factors",
            views=["mathematics", "research_obligations"],
            rule_description="Both equal report and distinct demand at the same pair (a,b) are jointly required.",
        ),
    ]

    comparison_obligations = find_comparison_obligations(fingerprinted, max_obligations=100)

    dag = {
        "schema": "aleph_declaration_dag_v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": revision,
        "preserved_education_dag": {
            "path": "fm/lean/Aleph/Education/aleph_dag.json",
            "total_files": edu_summary.get("total_files"),
            "total_theorems": edu_summary.get("total_theorems"),
        },
        "edge_kinds": list(EDGE_KINDS),
        "graph_views": {k: sorted(v) for k, v in GRAPH_VIEWS.items()},
        "declaration_nodes_count": len(decl_nodes),
        "declaration_nodes": decl_nodes,
        "edges": edges,
        "inference_nodes": inference_nodes,
        "comparison_obligations": comparison_obligations,
    }

    out_path = out_path.resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(dag, ensure_ascii=False), encoding="utf-8")

    edge_kind_counts = collections.Counter(e["kind"] for e in edges)
    prov_counts = collections.Counter(e["provenance_class"] for e in edges)
    view_counts = {v: len(filter_graph_view(dag, v)["edges"]) for v in GRAPH_VIEWS}

    receipt = {
        "schema": "aleph_extended_dag_receipt/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": revision,
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
        "preserved_education_dag": dag["preserved_education_dag"],
        "declaration_nodes": len(decl_nodes),
        "total_edges": len(edges),
        "edges_by_kind": dict(sorted(edge_kind_counts.items())),
        "edges_by_provenance": dict(sorted(prov_counts.items())),
        "conjunctive_inference_nodes": len(inference_nodes),
        "comparison_obligations_emitted": len(comparison_obligations),
        "comparison_obligations_sample": comparison_obligations[:10],
        "edges_per_graph_view": view_counts,
        "output_dag_json": str(out_path.relative_to(REPO_ROOT)).replace("\\", "/"),
    }
    receipt_path = receipt_path.resolve()
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build extended Aleph declaration DAG and fingerprints")
    parser.add_argument("--out", default=str(DEFAULT_OUT))
    parser.add_argument("--receipt", default=str(DEFAULT_RECEIPT))
    args = parser.parse_args(argv)
    receipt = build_extended_dag(out_path=Path(args.out), receipt_path=Path(args.receipt))
    print(
        json.dumps(
            {
                "declaration_nodes": receipt["declaration_nodes"],
                "total_edges": receipt["total_edges"],
                "edges_by_provenance": receipt["edges_by_provenance"],
                "comparison_obligations_emitted": receipt["comparison_obligations_emitted"],
                "edges_per_graph_view": receipt["edges_per_graph_view"],
                "elapsed_seconds": receipt["elapsed_seconds"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
