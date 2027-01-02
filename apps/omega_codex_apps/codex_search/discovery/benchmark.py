"""Hybrid retrieval benchmark over the declaration-aware Aleph/Math/LLR/BQNF pilot.

Fixes Section 4 retrieval & metric findings:
1. Lanes abstain when score <= tau_i (no positive RRF contribution from
   zero-evidence rankings).
2. Strict exact/suffix FQN matching (removes loose substring ``exp in fqn``).
3. Separates single-target ``hit_at_K`` from multi-target ``recall_at_K``,
   evaluates ``matched_target_hypothesis_recall_at_10`` ONLY on matched target
   declarations (not anywhere in 10 unrelated docs), and reports ``irrelevant_rate_at_10``.
4. Reads append-only embedding shards via ``load_shard_cache``.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import collections
import json
import math
import re
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models.identifiers import estimate_tokens
from omega_engine_applications.omega_codex_apps.codex_search.discovery.embed_pilot import load_shard_cache
from omega_engine_applications.omega_codex_apps.codex_search.discovery.fingerprints import extract_structural_tags, structural_skeleton
from omega_engine_applications.omega_codex_apps.codex_search.pg_library.ingest import embed_texts_with_provider
from omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader import PINNED_MODEL, RRF_K

REPO_ROOT = Path(__file__).resolve().parents[4]
CORPUS_PATH = REPO_ROOT / "apps" / "codex_search" / "state" / "pilot_corpus.jsonl"
SHARDS_DIR = REPO_ROOT / "apps" / "codex_search" / "state" / "embed_shards"
DAG_PATH = REPO_ROOT / "apps" / "codex_search" / "state" / "aleph_declaration_dag_v1.json"
EMBED_RECEIPT_PATH = Path(__file__).resolve().parent / "receipts" / "embedding_pilot_receipt.json"
DEFAULT_QUESTIONS = Path(__file__).resolve().parent / "eval_questions_v1.json"
DEFAULT_RECEIPT = Path(__file__).resolve().parent / "receipts" / "hybrid_benchmark_receipt.json"

TOKEN_RE = re.compile(r"[A-Za-z0-9_]+")

# Pre-registered abstention thresholds (not tuned on holdout).
ABSTENTION_THRESHOLDS = {
    "lexical": 0.0,
    "dependency": 0.0,
    "structural": 0.25,
    "vector": 0.45,
}


def tokenize(text: str) -> list[str]:
    parts: list[str] = []
    for raw in TOKEN_RE.findall(text):
        parts.append(raw.lower())
        for sub in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?=[A-Z]|$)|[0-9]+", raw):
            low = sub.lower()
            if low and low != raw.lower():
                parts.append(low)
    return parts


def _load_corpus(corpus_path: Path) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    with corpus_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            if line.strip():
                records.append(json.loads(line))
    return records


def _build_bm25_index(records: list[dict[str, Any]]) -> dict[str, Any]:
    doc_tokens: list[list[str]] = []
    fqn_tokens: list[set[str]] = []
    df: dict[str, int] = collections.Counter()
    for rec in records:
        text = rec["fingerprints"]["retrieval_text"]
        toks = tokenize(text)
        doc_tokens.append(toks)
        fqn_tokens.append(set(tokenize(rec.get("fqn") or "")))
        for t in set(toks):
            df[t] += 1
    avg_dl = sum(len(t) for t in doc_tokens) / max(1, len(doc_tokens))
    return {
        "doc_tokens": doc_tokens,
        "fqn_tokens": fqn_tokens,
        "df": df,
        "avg_dl": avg_dl,
        "n_docs": len(records),
    }


def rank_lexical(
    query: str, records: list[dict[str, Any]], bm25: dict[str, Any]
) -> list[tuple[int, float]]:
    q_toks = tokenize(query)
    if not q_toks:
        return [(i, 0.0) for i in range(len(records))]
    n_docs = bm25["n_docs"]
    avg_dl = bm25["avg_dl"] or 1.0
    df = bm25["df"]
    k1 = 1.5
    b = 0.75
    scores: list[tuple[float, int]] = []
    q_set = set(q_toks)
    for idx, toks in enumerate(bm25["doc_tokens"]):
        dl = len(toks) or 1
        tf_map = collections.Counter(toks)
        score = 0.0
        for qt in q_toks:
            tf = tf_map.get(qt, 0)
            if tf == 0:
                continue
            idf = math.log(1.0 + (n_docs - df.get(qt, 0) + 0.5) / (df.get(qt, 0) + 0.5))
            denom = tf + k1 * (1.0 - b + b * dl / avg_dl)
            score += idf * (tf * (k1 + 1.0)) / denom
        fqn_overlap = len(q_set & bm25["fqn_tokens"][idx])
        score += 1.5 * fqn_overlap
        scores.append((score, idx))
    scores.sort(key=lambda x: (-x[0], x[1]))
    return [(idx, sc) for sc, idx in scores]


def _build_dep_graph(dag_path: Path) -> dict[str, set[str]]:
    adj: dict[str, set[str]] = collections.defaultdict(set)
    if not dag_path.is_file():
        return adj
    dag = json.loads(dag_path.read_text(encoding="utf-8"))
    for edge in dag.get("edges", []):
        src = str(edge.get("src") or "")
        dst = str(edge.get("dst") or "")
        for prefix in ("fqn:", "mod:", "ir:", "sci:", "term:", "hyp:", "elab:", "src:"):
            if src.startswith(prefix):
                src = src[len(prefix) :]
            if dst.startswith(prefix):
                dst = dst[len(prefix) :]
        if src and dst and src != dst:
            adj[src].add(dst)
            adj[dst].add(src)
    return adj


def rank_dependency(
    query: str,
    records: list[dict[str, Any]],
    bm25: dict[str, Any],
    adj: dict[str, set[str]],
    seed_fqns: list[str] | None = None,
) -> list[tuple[int, float]]:
    """Expand 1-2 hops ONLY from explicit seed FQNs (abstains with 0.0 when no seeds)."""
    seeds = list(seed_fqns or [])
    if not seeds:
        return [(idx, 0.0) for idx in range(len(records))]
    hop1: set[str] = set()
    hop2: set[str] = set()
    for s in seeds:
        hop1 |= adj.get(s, set())
    for n1 in hop1:
        hop2 |= adj.get(n1, set())
    seed_set = set(seeds)

    scores: list[tuple[float, int]] = []
    for idx, rec in enumerate(records):
        fqn = rec.get("fqn") or ""
        mod = rec.get("module") or ""
        score = 0.0
        if fqn in hop1:
            score += 3.0
        elif fqn in hop2:
            score += 1.5
        if fqn in seed_set:
            score += 2.0
        if mod in hop1:
            score += 1.0
        for dep in rec.get("statement_deps") or []:
            if dep in seed_set or dep in hop1:
                score += 1.0
        scores.append((score, idx))
    scores.sort(key=lambda x: (-x[0], x[1]))
    return [(idx, sc) for sc, idx in scores]


def rank_structural(
    query: str,
    records: list[dict[str, Any]],
    query_tags: list[str] | None = None,
) -> list[tuple[int, float]]:
    q_tags = set(query_tags or extract_structural_tags(query, "", query))
    q_toks = set(tokenize(query))
    kw_tag_map = {
        "obstruction": "obstruction_pattern",
        "factor": "factorization_pattern",
        "decode": "factorization_pattern",
        "quotient": "quotient_descent",
        "congruence": "quotient_descent",
        "refinement": "refinement_chain",
        "stabiliz": "refinement_chain",
        "canonical": "canonical_normal_form",
        "llr": "canonical_normal_form",
        "bqnf": "canonical_normal_form",
        "coboundary": "cochain_exactness",
        "cochain": "cochain_exactness",
        "exact": "cochain_exactness",
        "finite": "decidable_finite",
    }
    for kw, tag in kw_tag_map.items():
        if any(kw in t for t in q_toks):
            q_tags.add(tag)

    q_skel = set(structural_skeleton(query).split())
    scores: list[tuple[float, int]] = []
    for idx, rec in enumerate(records):
        fp = rec.get("fingerprints") or {}
        r_tags = set(fp.get("structural_tags") or [])
        tag_jacc = len(q_tags & r_tags) / max(1, len(q_tags | r_tags)) if (q_tags or r_tags) else 0.0
        r_skel = set(structural_skeleton(fp.get("alpha_normalized_type") or "").split())
        skel_jacc = len(q_skel & r_skel) / max(1, len(q_skel | r_skel)) if q_skel else 0.0
        score = 3.0 * tag_jacc + 1.0 * skel_jacc
        scores.append((score, idx))
    scores.sort(key=lambda x: (-x[0], x[1]))
    return [(idx, sc) for sc, idx in scores]


def rank_vector(q_vec: np.ndarray, corpus_mat: np.ndarray) -> list[tuple[int, float]]:
    if corpus_mat.shape[0] == 0:
        return []
    sims = corpus_mat @ q_vec
    order = np.argsort(-sims, kind="stable")
    return [(int(i), float(sims[i])) for i in order]


def rank_hybrid_rrf_abstaining(
    lane_outputs: list[tuple[list[tuple[int, float]], float, float]],
    n_docs: int,
    *,
    k: int = RRF_K,
) -> list[tuple[int, float]]:
    """Abstaining RRF fusion: S(d|q) = sum_i w_i * 1[s_i > tau_i] / (k + rank_i).

    Lanes with no items exceeding ``tau_i`` contribute 0 rather than noisy ranks.
    """
    scores = np.zeros(n_docs, dtype=np.float64)
    for scored_ranking, tau, weight in lane_outputs:
        admitted_rank = 0
        for idx, sc in scored_ranking:
            if sc <= tau:
                continue
            admitted_rank += 1
            if admitted_rank > 200:
                break
            scores[idx] += weight / (k + admitted_rank)
    order = np.argsort(-scores, kind="stable")
    return [(int(i), float(scores[i])) for i in order]


def _matches_target(fqn: str, expected_target: str) -> bool:
    """Exact FQN or exact dot-suffix match (no loose substring matching)."""
    return fqn == expected_target or fqn.endswith("." + expected_target)


def _evaluate_method(
    name: str,
    questions: list[dict[str, Any]],
    rank_fn: Any,
    records: list[dict[str, Any]],
) -> dict[str, Any]:
    latencies_ms: list[float] = []
    per_question: list[dict[str, Any]] = []

    for q in questions:
        t0 = time.perf_counter()
        scored = rank_fn(q)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        latencies_ms.append(elapsed_ms)

        expected_list = list(q["expected_targets"])
        top5 = [idx for idx, _ in scored[:5]]
        top10 = [idx for idx, _ in scored[:10]]
        top5_fqns = [records[i]["fqn"] for i in top5]
        top10_fqns = [records[i]["fqn"] for i in top10]

        def _matched_targets(fqns: list[str]) -> set[str]:
            return {exp for exp in expected_list if any(_matches_target(fqn, exp) for fqn in fqns)}

        matched5 = _matched_targets(top5_fqns)
        matched10 = _matched_targets(top10_fqns)
        hit5 = len(matched5) > 0
        hit10 = len(matched10) > 0
        recall5 = len(matched5) / max(1, len(expected_list))
        recall10 = len(matched10) / max(1, len(expected_list))

        rr = 0.0
        for pos, fqn in enumerate(top10_fqns, start=1):
            if any(_matches_target(fqn, exp) for exp in expected_list):
                rr = 1.0 / pos
                break

        # Premise/hypothesis check ONLY on matched target records in top-10 (not unrelated docs).
        hyp_terms = [t.lower() for t in (q.get("expected_hypothesis_terms") or [])]
        matched_indices = [
            i for i in top10 if any(_matches_target(records[i]["fqn"], exp) for exp in expected_list)
        ]
        if hyp_terms and matched_indices:
            hyp_hit = any(
                all(ht in records[i]["fingerprints"]["retrieval_text"].lower() for ht in hyp_terms)
                for i in matched_indices
            )
        elif not hyp_terms and matched_indices:
            hyp_hit = True
        else:
            hyp_hit = False

        relevant_docs_in_top10 = len(matched_indices)
        irrelevant_rate_10 = (len(top10) - relevant_docs_in_top10) / max(1, len(top10))

        packet_text = "\n---\n".join(records[i]["fingerprints"]["retrieval_text"] for i in top10)
        toks = estimate_tokens(packet_text)
        subjects = sorted({records[i].get("subject", "") for i in top10})

        per_question.append(
            {
                "id": q["id"],
                "split": q["split"],
                "category": q["category"],
                "hit_at_5": hit5,
                "hit_at_10": hit10,
                "multi_target_recall_at_5": round(recall5, 4),
                "multi_target_recall_at_10": round(recall10, 4),
                "reciprocal_rank": round(rr, 4),
                "matched_target_hypothesis_hit_at_10": hyp_hit,
                "irrelevant_rate_at_10": round(irrelevant_rate_10, 4),
                "packet_estimated_tokens": toks,
                "distinct_subjects_in_top10": len(subjects),
                "top5_fqns": top5_fqns,
            }
        )

    def _agg(subset: list[dict[str, Any]]) -> dict[str, Any]:
        n = max(1, len(subset))
        return {
            "count": len(subset),
            "hit_at_5": round(sum(1 for r in subset if r["hit_at_5"]) / n, 4),
            "hit_at_10": round(sum(1 for r in subset if r["hit_at_10"]) / n, 4),
            "multi_target_recall_at_5": round(sum(r["multi_target_recall_at_5"] for r in subset) / n, 4),
            "multi_target_recall_at_10": round(sum(r["multi_target_recall_at_10"] for r in subset) / n, 4),
            "mrr_at_10": round(sum(r["reciprocal_rank"] for r in subset) / n, 4),
            "matched_target_hypothesis_recall_at_10": round(
                sum(1 for r in subset if r["matched_target_hypothesis_hit_at_10"]) / n, 4
            ),
            "mean_irrelevant_rate_at_10": round(sum(r["irrelevant_rate_at_10"] for r in subset) / n, 4),
            "mean_packet_estimated_tokens": round(sum(r["packet_estimated_tokens"] for r in subset) / n, 1),
            "mean_distinct_subjects_top10": round(sum(r["distinct_subjects_in_top10"] for r in subset) / n, 2),
        }

    known = [r for r in per_question if r["split"] == "known_target"]
    holdout = [r for r in per_question if r["split"] == "holdout"]
    by_cat: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in per_question:
        by_cat[r["category"]].append(r)

    latencies_sorted = sorted(latencies_ms)
    median_ms = latencies_sorted[len(latencies_sorted) // 2] if latencies_sorted else 0.0

    return {
        "method": name,
        "overall": _agg(per_question),
        "known_target": _agg(known),
        "holdout": _agg(holdout),
        "by_category": {cat: _agg(rows) for cat, rows in sorted(by_cat.items())},
        "median_latency_ms": round(median_ms, 2),
        "per_question": per_question,
    }


def run_benchmark(
    *,
    corpus_path: Path = CORPUS_PATH,
    shards_dir: Path = SHARDS_DIR,
    dag_path: Path = DAG_PATH,
    questions_path: Path = DEFAULT_QUESTIONS,
    receipt_path: Path = DEFAULT_RECEIPT,
) -> dict[str, Any]:
    records = _load_corpus(corpus_path)
    questions_payload = json.loads(questions_path.read_text(encoding="utf-8"))
    questions = questions_payload["questions"]

    bm25 = _build_bm25_index(records)
    adj = _build_dep_graph(dag_path)

    vid_to_vec, _ = load_shard_cache(shards_dir)
    corpus_mat = np.stack([vid_to_vec[r["fingerprints"]["vector_id"]] for r in records])
    norms = np.linalg.norm(corpus_mat, axis=1, keepdims=True)
    norms[norms == 0] = 1.0
    corpus_mat = corpus_mat / norms

    q_texts = [q["query"] for q in questions]
    q_vecs_raw, _ = embed_texts_with_provider(
        q_texts,
        provider="fastembed-cpu",
        model_name=PINNED_MODEL,
        batch_size=32,
        input_type="query",
    )
    q_vecs: dict[str, np.ndarray] = {}
    for q, vec in zip(questions, q_vecs_raw):
        arr = np.asarray(vec, dtype=np.float32)
        nrm = np.linalg.norm(arr)
        q_vecs[q["id"]] = arr / (nrm if nrm > 0 else 1.0)

    n_docs = len(records)
    methods = [
        ("A_lexical", lambda q: rank_lexical(q["query"], records, bm25)),
        ("B_dependency_neighborhood", lambda q: rank_dependency(q["query"], records, bm25, adj, q.get("seed_fqns"))),
        ("C_structural_fingerprint", lambda q: rank_structural(q["query"], records, q.get("structural_tags"))),
        ("D_vector_bge_small", lambda q: rank_vector(q_vecs[q["id"]], corpus_mat)),
        (
            "E_hybrid_rrf_abstaining",
            lambda q: rank_hybrid_rrf_abstaining(
                [
                    (rank_lexical(q["query"], records, bm25), ABSTENTION_THRESHOLDS["lexical"], 1.0),
                    (
                        rank_dependency(q["query"], records, bm25, adj, q.get("seed_fqns")),
                        ABSTENTION_THRESHOLDS["dependency"],
                        1.0,
                    ),
                    (
                        rank_structural(q["query"], records, q.get("structural_tags")),
                        ABSTENTION_THRESHOLDS["structural"],
                        0.5,
                    ),
                    (rank_vector(q_vecs[q["id"]], corpus_mat), ABSTENTION_THRESHOLDS["vector"], 1.0),
                ],
                n_docs,
            ),
        ),
    ]

    results = [_evaluate_method(name, questions, fn, records) for name, fn in methods]
    embed_receipt = (
        json.loads(EMBED_RECEIPT_PATH.read_text(encoding="utf-8")) if EMBED_RECEIPT_PATH.is_file() else {}
    )

    receipt = {
        "schema": "aleph_hybrid_benchmark_receipt/v2",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "questions_file": str(questions_path.relative_to(REPO_ROOT)).replace("\\", "/"),
        "questions_total": len(questions),
        "known_target_count": sum(1 for q in questions if q["split"] == "known_target"),
        "holdout_count": sum(1 for q in questions if q["split"] == "holdout"),
        "pilot_corpus_occurrences": len(records),
        "abstention_thresholds": ABSTENTION_THRESHOLDS,
        "matching_rule": "exact_or_dot_suffix_only",
        "embedding_throughput_vectors_per_sec": embed_receipt.get("throughput_vectors_per_sec"),
        "embeddings_shards_total_bytes": embed_receipt.get("embeddings_shards_total_bytes"),
        "summary_comparison": [
            {
                "method": r["method"],
                "overall_hit_at_5": r["overall"]["hit_at_5"],
                "overall_hit_at_10": r["overall"]["hit_at_10"],
                "overall_multi_target_recall_at_10": r["overall"]["multi_target_recall_at_10"],
                "overall_mrr_at_10": r["overall"]["mrr_at_10"],
                "holdout_hit_at_5": r["holdout"]["hit_at_5"],
                "holdout_hit_at_10": r["holdout"]["hit_at_10"],
                "holdout_multi_target_recall_at_10": r["holdout"]["multi_target_recall_at_10"],
                "holdout_mrr_at_10": r["holdout"]["mrr_at_10"],
                "matched_target_hypothesis_recall_at_10": r["overall"]["matched_target_hypothesis_recall_at_10"],
                "mean_irrelevant_rate_at_10": r["overall"]["mean_irrelevant_rate_at_10"],
                "mean_packet_estimated_tokens": r["overall"]["mean_packet_estimated_tokens"],
                "median_latency_ms": r["median_latency_ms"],
            }
            for r in results
        ],
        "detailed_results": results,
    }
    receipt_path = receipt_path.resolve()
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run abstaining hybrid retrieval benchmark")
    parser.add_argument("--questions", default=str(DEFAULT_QUESTIONS))
    parser.add_argument("--receipt", default=str(DEFAULT_RECEIPT))
    args = parser.parse_args(argv)
    receipt = run_benchmark(questions_path=Path(args.questions), receipt_path=Path(args.receipt))
    print(json.dumps(receipt["summary_comparison"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
