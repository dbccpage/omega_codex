"""Token-cost measurement for span retrieval versus whole-file reading.

Two measurements, both read-only:

1. ``repo_code``: the DDC and operad Rust sources are cut into the same
   320-word / 24-word-overlap windows that ``omega_library`` uses, embedded
   in memory with the same pinned model, and searched by cosine similarity.
   Nothing is written to PostgreSQL. For each question the target file and a
   marker line are fixed in advance; a question counts as answered when a
   retrieved window contains the marker.

   Task: put the code that answers one question in front of a model.
   Comparison class: (a) a top-k window packet; (b) the whole target file,
   which presumes the reader already knows the file; (c) the whole corpus.
   Cost measure: input tokens of the text handed to the model, reported with
   the atlas estimator (max(words*1.35, utf8_bytes/4)) and with tiktoken
   ``o200k_base``.

2. ``library``: token-budgeted packets from the live ``omega_library``
   compared with the full text of every work the packet cites. Relevance of
   the passages is not judged here.

Usage::

    py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.token_cost_benchmark --out receipt.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import statistics
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models.identifiers import TOKEN_ESTIMATE_METHOD, estimate_tokens
from omega_engine_applications.omega_codex_apps.codex_search.pg_library import library_reader as lr
from omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_v2 import CHUNK_WORDS, OVERLAP_WORDS, spans_for_text

ROOT = Path(__file__).resolve().parents[4]
CODE_DIRS = (
    "code/rust/wdp/ddc",
    "code/rust/protocol/operads",
    "code/rust/protocol/operad_canon",
    "code/rust/protocol/pfp_operads",
)
DEFAULT_LIBRARY_DIR = Path(r"C:\Users\a343o\source\repos\math-omega-library")


@dataclass(frozen=True)
class CodeQuestion:
    query: str
    target: str
    marker: str


# Questions are written without the marker identifier; the marker is the declaration a reader needs.
CODE_QUESTIONS: tuple[CodeQuestion, ...] = (
    CodeQuestion(
        "Which eight lawful transition letters make up the discrete deformation alphabet?",
        "code/rust/wdp/ddc/ddc_alphabet.rs",
        "pub enum DdcOp {",
    ),
    CodeQuestion(
        "What closed list of reasons may a typed refusal step carry?",
        "code/rust/wdp/ddc/ddc_alphabet.rs",
        "pub enum RefusalReason {",
    ),
    CodeQuestion(
        "How is a transition letter chosen by comparing state metrics before and after a step?",
        "code/rust/wdp/ddc/ddc_trace.rs",
        "pub fn assign_letter(",
    ),
    CodeQuestion(
        "How are repeated letter sequences counted as motifs in recorded move words?",
        "code/rust/wdp/ddc/motif.rs",
        "pub fn mine_ddc_ngrams(",
    ),
    CodeQuestion(
        "How does the move graph record loops of moves that make no progress?",
        "code/rust/wdp/ddc/move_network.rs",
        "pub struct FutileCycle {",
    ),
    CodeQuestion(
        "How is a recorded trace split into obstruction episodes?",
        "code/rust/wdp/ddc/episode.rs",
        "pub struct EpisodeSegmenter {",
    ),
    CodeQuestion(
        "How is the boundary map of a simplex built over binary coefficients at a given degree?",
        "code/rust/wdp/ddc/degree_tower.rs",
        "pub fn simplex_boundary_segment(",
    ),
    CodeQuestion(
        "Where are the agent work packet and the proposal bytes checked to produce a gate receipt?",
        "code/rust/wdp/ddc/agent_contract.rs",
        "pub fn verify_bytes(",
    ),
    CodeQuestion(
        "What witness shows that composing operations in a planar operad is associative?",
        "code/rust/protocol/operads/planar.rs",
        "pub fn associativity_witness(",
    ),
    CodeQuestion(
        "What thresholds decide when an immune danger signal blocks a substitution?",
        "code/rust/protocol/operads/policy.rs",
        "pub struct DangerSignalPolicy {",
    ),
    CodeQuestion(
        "What witness records that a workflow tree composes into a quotient class?",
        "code/rust/protocol/operads/workflow_quotient.rs",
        "pub struct TreeCompositionWitness {",
    ),
    CodeQuestion(
        "How are problems found in a listing of skills that exceeds a size budget?",
        "code/rust/protocol/operads/skill_listing.rs",
        "pub fn listing_problems(",
    ),
    CodeQuestion(
        "Which colours can an operad type carry in the canonical operad catalogue?",
        "code/rust/protocol/operad_canon/lib.rs",
        "pub enum OperadColour {",
    ),
    CodeQuestion(
        "How is the remaining attempt fuel tracked when a prompt is retried with its residual?",
        "code/rust/protocol/pfp_operads/families/attempts.rs",
        "pub struct Fuel {",
    ),
)

LIBRARY_QUESTIONS: tuple[str, ...] = (
    "Page and Wootters relational time from a clock subsystem",
    "associativity and unit laws for operad substitution",
    "sheaf cohomology as the obstruction to gluing local sections",
    "mutually unbiased bases in dimension six",
    "cochains and the coboundary operator in discrete exterior calculus",
    "formalizing category theory in a proof assistant",
)


def _norm(text: str) -> str:
    return " ".join(text.split())


def _tiktoken_counter() -> tuple[str, Any]:
    try:
        import tiktoken

        enc = tiktoken.get_encoding("o200k_base")
        return "o200k_base", lambda s: len(enc.encode(s, disallowed_special=()))
    except Exception as exc:  # tokenizer files may be absent offline
        return f"unavailable: {type(exc).__name__}", None


def _git_head() -> str:
    try:
        return subprocess.run(
            ["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True, text=True, check=True
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


def _summary(values: Sequence[float]) -> dict[str, float]:
    if not values:
        return {}
    return {
        "min": round(min(values), 4),
        "median": round(statistics.median(values), 4),
        "max": round(max(values), 4),
        "mean": round(statistics.fmean(values), 4),
    }


def load_code_corpus(root: Path = ROOT, dirs: Sequence[str] = CODE_DIRS) -> list[dict[str, Any]]:
    files: list[dict[str, Any]] = []
    for rel in dirs:
        base = root / rel
        if not base.is_dir():
            raise FileNotFoundError(f"corpus directory missing: {rel}")
        for path in sorted(base.rglob("*.rs")):
            text = path.read_text(encoding="utf-8", errors="replace")
            files.append({"path": path.relative_to(root).as_posix(), "text": text})
    if not files:
        raise RuntimeError("code corpus is empty")
    return files


def run_repo_code(
    k: int, count_tiktoken: Any, *, chunk_words: int = CHUNK_WORDS, overlap_words: int = OVERLAP_WORDS
) -> dict[str, Any]:
    import numpy as np

    from omega_engine_applications.omega_codex_apps.codex_search.pg_library.ingest import embed_texts_with_provider

    files = load_code_corpus()
    by_path = {f["path"]: f for f in files}
    for q in CODE_QUESTIONS:
        if q.target not in by_path:
            raise RuntimeError(f"target file missing from corpus: {q.target}")
        if _norm(q.marker) not in _norm(by_path[q.target]["text"]):
            raise RuntimeError(f"marker {q.marker!r} not found in {q.target}")

    windows: list[dict[str, Any]] = []
    for file_index, f in enumerate(files):
        for ordinal, w in enumerate(spans_for_text(f["text"], chunk_words=chunk_words, overlap_words=overlap_words)):
            windows.append({"file_index": file_index, "path": f["path"], "ordinal": ordinal, **w})

    t0 = time.perf_counter()
    vecs, model = embed_texts_with_provider(
        [w["body"] for w in windows],
        provider="fastembed-cpu",
        model_name=lr.PINNED_MODEL,
        batch_size=32,
        input_type="passage",
    )
    embed_corpus_s = time.perf_counter() - t0
    matrix = np.asarray(vecs, dtype=np.float32)
    matrix /= np.linalg.norm(matrix, axis=1, keepdims=True)

    corpus_text = "\n".join(f["text"] for f in files)
    corpus_est = estimate_tokens(corpus_text)
    corpus_tik = count_tiktoken(corpus_text) if count_tiktoken else None

    rows: list[dict[str, Any]] = []
    for q in CODE_QUESTIONS:
        qv, model = embed_texts_with_provider(
            [q.query], provider="fastembed-cpu", model_name=lr.PINNED_MODEL, input_type="query", _cached_model=model
        )
        qvec = np.asarray(qv[0], dtype=np.float32)
        qvec /= np.linalg.norm(qvec)
        sims = matrix @ qvec
        order = np.argsort(-sims, kind="stable")
        first_hit_rank = None
        target_file_rank = None
        marker = _norm(q.marker)
        for rank, idx in enumerate(order, start=1):
            w = windows[int(idx)]
            if w["path"] != q.target:
                continue
            if target_file_rank is None:
                target_file_rank = rank
            if marker in w["body"]:
                first_hit_rank = rank
                break
        top = [windows[int(i)] for i in order[:k]]
        hits = [
            lr.Hit(
                span_id=f"{w['path']}:{w['ordinal']}",
                book=w["file_index"] + 1,
                title=w["path"],
                filename=w["path"],
                call_number=w["path"],
                line_start=w["line_start"],
                line_end=w["line_end"],
                lanes={"cosine": float(sims[int(i)])},
            )
            for w, i in zip(top, order[:k])
        ]
        bodies = {h.span_id: w["body"] for h, w in zip(hits, top)}
        packet = lr.assemble_packet(
            q.query, hits, bodies, token_budget=lr.MAX_TOKEN_BUDGET, max_spans_per_book=k
        )
        packet_text = json.dumps(packet, ensure_ascii=False)
        target_text = by_path[q.target]["text"]
        row = {
            "query": q.query,
            "target": q.target,
            "marker": q.marker,
            "first_hit_rank": first_hit_rank,
            "target_file_first_rank": target_file_rank,
            "hit_at_k": first_hit_rank is not None and first_hit_rank <= k,
            "packet_passages": len(packet["passages"]),
            "packet_truncated": any(p["truncated"] for p in packet["passages"]),
            "packet_tokens_est": packet["estimated_tokens_used"],
            "target_file_tokens_est": estimate_tokens(target_text),
            "corpus_tokens_est": corpus_est,
        }
        if count_tiktoken:
            row["packet_tokens_o200k"] = count_tiktoken(packet_text)
            row["target_file_tokens_o200k"] = count_tiktoken(target_text)
            row["corpus_tokens_o200k"] = corpus_tik
        row["packet_over_file_est"] = round(row["packet_tokens_est"] / row["target_file_tokens_est"], 4)
        row["packet_over_corpus_est"] = round(row["packet_tokens_est"] / corpus_est, 6)
        rows.append(row)

    hits_k = [r for r in rows if r["hit_at_k"]]
    return {
        "corpus": {
            "dirs": list(CODE_DIRS),
            "files": len(files),
            "bytes": sum(len(f["text"].encode("utf-8")) for f in files),
            "windows": len(windows),
            "chunk_words": chunk_words,
            "overlap_words": overlap_words,
            "tokens_est": corpus_est,
            "tokens_o200k": corpus_tik,
            "sha256_of_concatenated_text": hashlib.sha256(corpus_text.encode("utf-8")).hexdigest(),
            "embed_seconds": round(embed_corpus_s, 2),
        },
        "k": k,
        "questions": rows,
        "aggregate": {
            "questions": len(rows),
            "hit_at_k": len(hits_k),
            "found_anywhere_in_ranking": sum(1 for r in rows if r["first_hit_rank"] is not None),
            "packet_tokens_est": _summary([r["packet_tokens_est"] for r in rows]),
            "target_file_tokens_est": _summary([r["target_file_tokens_est"] for r in rows]),
            "packet_over_file_est_all": _summary([r["packet_over_file_est"] for r in rows]),
            "packet_over_file_est_hits_only": _summary([r["packet_over_file_est"] for r in hits_k]),
            "questions_where_packet_exceeds_file": sum(1 for r in rows if r["packet_over_file_est"] > 1),
            "packet_over_corpus_est": _summary([r["packet_over_corpus_est"] for r in rows]),
        },
    }


def _work_full_text(conn: Any, book: int, filename: str, library_dir: Path) -> tuple[str, str]:
    path = library_dir / filename
    if path.is_file():
        return path.read_text(encoding="utf-8", errors="replace"), "library_file"
    rows = conn.execute(
        """
        SELECT b.body FROM omega_library.span s
          JOIN omega_library.text_body b ON b.text_sha = s.text_sha
         WHERE s.book = %s ORDER BY s.ordinal
        """,
        (book,),
    ).fetchall()
    return "\n".join(r[0] for r in rows), "span_concat_with_overlap"


def run_library(token_budget: int, count_tiktoken: Any, library_dir: Path) -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    with lr.connect_read_only() as conn:
        for query in LIBRARY_QUESTIONS:
            t0 = time.perf_counter()
            packet = lr.build_packet(query, token_budget=token_budget)
            elapsed = time.perf_counter() - t0
            books = {}
            for p in packet["passages"]:
                books.setdefault(p["book"], p["filename"])
            full_est = 0
            full_tik = 0
            sources: dict[str, int] = {}
            for book, filename in books.items():
                text, source = _work_full_text(conn, book, filename, library_dir)
                sources[source] = sources.get(source, 0) + 1
                full_est += estimate_tokens(text)
                if count_tiktoken:
                    full_tik += count_tiktoken(text)
            packet_text = json.dumps(packet, ensure_ascii=False)
            row = {
                "query": query,
                "seconds": round(elapsed, 3),
                "passages": len(packet["passages"]),
                "distinct_works": len(books),
                "lane_counts": packet.get("lane_counts"),
                "packet_tokens_est": packet["estimated_tokens_used"],
                "cited_works_full_tokens_est": full_est,
                "full_text_sources": sources,
                "packet_over_full_est": round(packet["estimated_tokens_used"] / full_est, 6) if full_est else None,
                "cited": [f"{p['lib_id']} {p['span_id']} {p['title'][:80]}" for p in packet["passages"]],
            }
            if count_tiktoken:
                row["packet_tokens_o200k"] = count_tiktoken(packet_text)
                row["cited_works_full_tokens_o200k"] = full_tik
            rows.append(row)
    return {
        "token_budget": token_budget,
        "questions": rows,
        "aggregate": {
            "packet_tokens_est": _summary([r["packet_tokens_est"] for r in rows]),
            "cited_works_full_tokens_est": _summary([r["cited_works_full_tokens_est"] for r in rows]),
            "packet_over_full_est": _summary([r["packet_over_full_est"] for r in rows if r["packet_over_full_est"]]),
            "seconds": _summary([r["seconds"] for r in rows]),
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--out", default=None, help="Write the JSON receipt here (default: stdout only)")
    parser.add_argument("--k", type=int, default=4)
    parser.add_argument("--chunk-words", type=int, default=CHUNK_WORDS, help="Window size for the code corpus")
    parser.add_argument("--overlap-words", type=int, default=OVERLAP_WORDS)
    parser.add_argument("--token-budget", type=int, default=lr.DEFAULT_TOKEN_BUDGET)
    parser.add_argument("--library-dir", default=str(DEFAULT_LIBRARY_DIR))
    parser.add_argument("--skip-library", action="store_true")
    parser.add_argument("--skip-code", action="store_true")
    args = parser.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")

    tik_name, counter = _tiktoken_counter()
    receipt: dict[str, Any] = {
        "schema": "omega_library_token_cost_receipt/v1",
        "git_head": _git_head(),
        "model": lr.PINNED_MODEL,
        "token_estimate_method": TOKEN_ESTIMATE_METHOD,
        "tiktoken_encoding": tik_name,
        "authority_effect": "None",
        "database_writes": 0,
    }
    if not args.skip_code:
        receipt["repo_code"] = run_repo_code(
            args.k, counter, chunk_words=args.chunk_words, overlap_words=args.overlap_words
        )
    if not args.skip_library:
        receipt["library"] = run_library(args.token_budget, counter, Path(args.library_dir))
        receipt["library_storage"] = lr.census()["bytes"]
    text = json.dumps(receipt, indent=2, ensure_ascii=False)
    if args.out:
        out = Path(args.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
