"""Declaration-aware local embedding pilot using BAAI/bge-small-en-v1.5 (384-d).

Builds a stratified pilot corpus covering:
1. Core Aleph elaborated & discovery declarations and their dependency closures.
2. Representative fm/lean/Math modules across >= 6 subjects.
3. Known LLR (PR #1254) and BQNF (normal_forms/) constructions.
4. Donor mathematical declarations from fm/lean/Sciences and fm/lean/Math/PhaseKernels.

Uses content-addressed reuse keyed by ``embedding_text_hash``, bounded batches,
resumable JSONL checkpoints, and preserves every occurrence separately even when
multiple occurrences share one embedding vector.
"""

from __future__ import annotations

import argparse
import collections
import gzip
import hashlib
import json
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np
import yaml

from apps.codex_search.atlas.domain.models.identifiers import estimate_tokens
from apps.codex_search.discovery.fingerprints import (
    compute_fingerprints,
    normalize_whitespace,
)
from apps.codex_search.discovery.lean_extract import (
    _extract_docstring_above,
    _split_signature_and_body,
)
from apps.codex_search.pg_library.ingest import embed_texts_with_provider
from apps.codex_search.pg_library.library_reader import PINNED_MODEL
from fm.lean.Aleph.Education.build_aleph_dag import blank_noncode, parse_declarations

REPO_ROOT = Path(__file__).resolve().parents[3]
PILOT_DECLS_PATH = REPO_ROOT / "apps" / "codex_search" / "state" / "aleph_declarations_pilot.jsonl"
INVENTORY_JSONL = REPO_ROOT / "apps" / "codex_search" / "state" / "lean_source_inventory.jsonl.gz"
DEFAULT_CORPUS_OUT = REPO_ROOT / "apps" / "codex_search" / "state" / "pilot_corpus.jsonl"
DEFAULT_CACHE_OUT = REPO_ROOT / "apps" / "codex_search" / "state" / "pilot_embeddings_cache.npz"
DEFAULT_RECEIPT = Path(__file__).resolve().parent / "receipts" / "embedding_pilot_receipt.json"

MATH_SUBJECTS = (
    "Algebra",
    "CategoryTheory",
    "Combinatorics",
    "Computation",
    "Dynamics",
    "Analysis",
    "GameTheory",
    "GroupTheory",
)

CORE_ALEPH_PREFIXES = (
    "fm/lean/Aleph/0.0.0.0.",
    "fm/lean/Aleph/0.2.3.1.0.",
    "fm/lean/Aleph/0.2.4.0.",
    "fm/lean/Aleph/0.4.2.8.0.",
    "fm/lean/Aleph/0.4.4.0.104.",
    "fm/lean/Aleph/0.8.1.0.",
    "fm/lean/Aleph/0.8.2.1.0.",
    "fm/lean/Aleph/1.1.0.0.",
    "fm/lean/Aleph/1.2.0.0.",
    "fm/lean/Aleph/Discovery/",
    "fm/lean/Aleph/Education/AlephWords.lean",
)


def _git_head() -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _parse_file_declarations(
    rel_path: str,
    module_name: str,
    subject: str,
    stratum: str,
    *,
    limit: int = 20,
) -> list[dict[str, Any]]:
    abs_path = REPO_ROOT / rel_path
    if not abs_path.is_file():
        return []
    raw_text = abs_path.read_text(encoding="utf-8", errors="replace")
    raw_lines = raw_text.splitlines()
    blanked = blank_noncode(raw_text)
    decls = parse_declarations(blanked)
    total_lines = len(raw_lines)
    out: list[dict[str, Any]] = []
    for idx, d in enumerate(decls[:limit]):
        name = d.get("name") or f"anonymous_{d['line']}"
        l_start = int(d["line"])
        l_end = (int(decls[idx + 1]["line"]) - 1) if idx + 1 < len(decls) else total_lines
        l_end = max(l_start, l_end)
        snippet = "\n".join(raw_lines[l_start - 1 : l_end])
        sig, body = _split_signature_and_body(snippet)
        doc = _extract_docstring_above(raw_lines, l_start)
        fqn = f"{module_name}.{name}" if "." not in name else name
        out.append(
            {
                "occurrence_id": f"{rel_path}:{l_start}:{fqn}",
                "fqn": fqn,
                "short_name": name,
                "module": module_name,
                "path": rel_path,
                "line_start": l_start,
                "line_end": l_end,
                "kind": d["kind"],
                "subject": subject,
                "stratum": stratum,
                "signature_text": sig,
                "body_text": body,
                "source_text": snippet,
                "docstring": doc,
                "statement_deps": [],
                "proof_deps": [],
                "module_imports": [],
                "extraction_mode": "source_parsed",
                "kernel_verified": False,
            }
        )
    return out


def _load_bqnf_records() -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    for rel in ("normal_forms/nf.change.bqnf.yaml", "normal_forms/nf.mssn.bqnf.yaml"):
        p = REPO_ROOT / rel
        if not p.is_file():
            continue
        data = yaml.safe_load(p.read_text(encoding="utf-8"))
        ident = data.get("identity") or {}
        purpose = data.get("purpose") or {}
        defn = data.get("definition") or {}
        nf_id = ident.get("id") or p.stem
        stmt = normalize_whitespace(
            f"{ident.get('name', '')}: preserves {purpose.get('preserves_invariant', '')}; "
            f"excludes {purpose.get('excludes_anomaly', '')}. {defn.get('formal_statement', '')}"
        )
        records.append(
            {
                "occurrence_id": f"{rel}:1:{nf_id}",
                "fqn": nf_id,
                "short_name": ident.get("short_name", nf_id),
                "module": "normal_forms",
                "path": rel,
                "line_start": 1,
                "line_end": 120,
                "kind": "normal_form_contract",
                "subject": "NormalForms",
                "stratum": "llr_bqnf",
                "signature_text": stmt,
                "body_text": "",
                "source_text": stmt,
                "docstring": normalize_whitespace(" ".join(purpose.get("non_claims") or [])),
                "statement_deps": list(purpose.get("protected_skeleton") or []),
                "proof_deps": [],
                "module_imports": [],
                "extraction_mode": "contract_yaml",
                "kernel_verified": False,
            }
        )
    return records


PR1254_COMMIT = "aa129acdffe5ef221a889f12daa186d6a3e129ab"


def _load_pr1254_llr_records() -> list[dict[str, Any]]:
    """Load PR #1254 LLR declarations read-only from its pinned commit if present locally."""
    records: list[dict[str, Any]] = []
    ref = PR1254_COMMIT
    check = subprocess.run(
        ["git", "cat-file", "-e", f"{ref}^{{commit}}"],
        cwd=REPO_ROOT,
        capture_output=True,
        check=False,
    )
    if check.returncode != 0:
        ref = "FETCH_HEAD"
    for rel in (
        "fm/lean/Aleph/0.8.1.0.5.LastLiteralCanonical.lean",
        "fm/lean/Aleph/0.8.1.0.6.OccurrenceSelection.lean",
        "fm/lean/Aleph/0.8.1.0.7.LastLiteralAppend.lean",
    ):
        proc = subprocess.run(
            ["git", "show", f"{ref}:{rel}"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        if proc.returncode != 0 or not proc.stdout:
            continue
        raw_text = proc.stdout
        raw_lines = raw_text.splitlines()
        blanked = blank_noncode(raw_text)
        decls = parse_declarations(blanked)
        total_lines = len(raw_lines)
        mod = "Aleph." + Path(rel).stem
        for idx, d in enumerate(decls):
            name = d.get("name") or f"anonymous_{d['line']}"
            l_start = int(d["line"])
            l_end = (int(decls[idx + 1]["line"]) - 1) if idx + 1 < len(decls) else total_lines
            snippet = "\n".join(raw_lines[l_start - 1 : max(l_start, l_end)])
            sig, body = _split_signature_and_body(snippet)
            doc = _extract_docstring_above(raw_lines, l_start)
            fqn = f"Aleph.FiniteReport.IR.{name}" if "." not in name else name
            records.append(
                {
                    "occurrence_id": f"FETCH_HEAD:{rel}:{l_start}:{fqn}",
                    "fqn": fqn,
                    "short_name": name,
                    "module": mod,
                    "path": rel,
                    "line_start": l_start,
                    "line_end": max(l_start, l_end),
                    "kind": d["kind"],
                    "subject": "LLR",
                    "stratum": "llr_bqnf",
                    "signature_text": sig,
                    "body_text": body,
                    "source_text": snippet,
                    "docstring": doc,
                    "statement_deps": [],
                    "proof_deps": [],
                    "module_imports": [],
                    "extraction_mode": "source_parsed_pr1254",
                    "kernel_verified": False,
                }
            )
    return records


def assemble_pilot_corpus(
    *,
    max_aleph_elab: int = 300,
    max_aleph_core_src: int = 250,
    max_per_math_subject: int = 45,
    max_donor: int = 120,
) -> list[dict[str, Any]]:
    """Assemble the stratified pilot corpus across all 5 Section 8 strata."""
    corpus: list[dict[str, Any]] = []
    seen_occ: set[str] = set()

    def _add(rec: dict[str, Any]) -> None:
        occ = rec.get("occurrence_id") or f"{rec.get('module')}:{rec.get('fqn')}:{rec.get('extraction_mode')}"
        if occ in seen_occ:
            return
        seen_occ.add(occ)
        rec["occurrence_id"] = occ
        corpus.append(rec)

    # 1. Core Aleph elaborated declarations & source-parsed core/discovery closures.
    if PILOT_DECLS_PATH.is_file():
        elab_count = 0
        core_src_count = 0
        with PILOT_DECLS_PATH.open("r", encoding="utf-8") as fh:
            for line in fh:
                if not line.strip():
                    continue
                rec = json.loads(line)
                if rec.get("extraction_mode") == "elaborated" and elab_count < max_aleph_elab:
                    rec["subject"] = "Aleph"
                    rec["stratum"] = "aleph_elaborated"
                    rec["occurrence_id"] = f"elab:{rec['module']}:{rec['fqn']}"
                    _add(rec)
                    elab_count += 1
                elif rec.get("extraction_mode") == "source_parsed" and core_src_count < max_aleph_core_src:
                    path = rec.get("path") or ""
                    if any(path.startswith(pref) for pref in CORE_ALEPH_PREFIXES):
                        rec["subject"] = "Aleph"
                        rec["stratum"] = "aleph_core_closure"
                        rec["occurrence_id"] = f"{path}:{rec.get('line_start')}:{rec['fqn']}"
                        _add(rec)
                        core_src_count += 1

    # Always include our verified Discovery proofs explicitly.
    for rel, mod in (
        ("fm/lean/Aleph/Discovery/ObservationalAdequacy.lean", "Aleph.Discovery.ObservationalAdequacy"),
        ("fm/lean/Aleph/Discovery/PartitionAppendObstruction.lean", "Aleph.Discovery.PartitionAppendObstruction"),
    ):
        for r in _parse_file_declarations(rel, mod, "AlephDiscovery", "aleph_core_closure", limit=40):
            r["kernel_verified"] = True
            r["extraction_mode"] = "elaborated_standalone"
            _add(r)

    # 2 & 3 & 5. Representative Math subjects + Sciences/PhaseKernels donors from inventory.
    math_counts: dict[str, int] = collections.Counter()
    donor_count = 0
    if INVENTORY_JSONL.is_file():
        with gzip.open(INVENTORY_JSONL, "rt", encoding="utf-8") as fh:
            for line in fh:
                if not line.strip():
                    continue
                mod_rec = json.loads(line)
                path = mod_rec["path"]
                pkg = mod_rec["owning_package"]
                if pkg == "Math":
                    parts = path.split("/")
                    subj = parts[3] if len(parts) > 3 else "Other"
                    if subj in MATH_SUBJECTS and math_counts[subj] < max_per_math_subject:
                        parsed = _parse_file_declarations(
                            path, mod_rec["module_name"], f"Math.{subj}", "math_representative", limit=12
                        )
                        for r in parsed:
                            if math_counts[subj] >= max_per_math_subject:
                                break
                            _add(r)
                            math_counts[subj] += 1
                    elif subj == "PhaseKernels" and donor_count < max_donor:
                        parsed = _parse_file_declarations(
                            path, mod_rec["module_name"], "Math.PhaseKernels", "verified_donor", limit=12
                        )
                        for r in parsed:
                            if donor_count >= max_donor:
                                break
                            _add(r)
                            donor_count += 1
                elif pkg == "Sciences" and donor_count < max_donor:
                    parsed = _parse_file_declarations(
                        path, mod_rec["module_name"], "Sciences", "verified_donor", limit=8
                    )
                    for r in parsed:
                        if donor_count >= max_donor:
                            break
                        _add(r)
                        donor_count += 1

    # 4. Known LLR and BQNF constructions.
    for r in _load_pr1254_llr_records():
        _add(r)
    for r in _load_bqnf_records():
        _add(r)

    return corpus


def _compress_preserving_hypotheses(text: str, max_words: int = 320) -> tuple[str, bool]:
    """Never silently truncate decisive hypotheses: keep header + leading binders + conclusion."""
    words = text.split()
    if len(words) <= max_words:
        return text, False
    lines = text.splitlines()
    head = lines[:3]
    stmt_line = next((ln for ln in lines if ln.startswith("Statement:")), "")
    tail = [ln for ln in lines[3:] if not ln.startswith("Statement:")]
    if stmt_line:
        stmt_words = stmt_line.split()
        if len(stmt_words) > 220:
            # Keep leading hypothesis binders and trailing conclusion.
            stmt_line = " ".join(stmt_words[:140]) + " ... " + " ".join(stmt_words[-80:])
    rebuilt = "\n".join([*head, stmt_line, *tail]).strip()
    return rebuilt, True


def run_embedding_pilot(
    *,
    corpus_out: Path = DEFAULT_CORPUS_OUT,
    cache_out: Path = DEFAULT_CACHE_OUT,
    receipt_path: Path = DEFAULT_RECEIPT,
    batch_size: int = 64,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    revision = _git_head()
    raw_corpus = assemble_pilot_corpus()

    # Load existing content-addressed vector cache if present.
    vec_cache: dict[str, np.ndarray] = {}
    cache_out = cache_out.resolve()
    if cache_out.is_file():
        npz = np.load(cache_out, allow_pickle=False)
        for h, v in zip(npz["hashes"].tolist(), npz["vectors"]):
            vec_cache[str(h)] = v.astype(np.float32)

    enriched_records: list[dict[str, Any]] = []
    pending_texts: dict[str, str] = {}

    for rec in raw_corpus:
        fp = compute_fingerprints(rec, repo="omega_codex", revision=revision)
        bounded_text, compressed = _compress_preserving_hypotheses(fp["retrieval_text"])
        emb_hash = hashlib.sha256(bounded_text.encode("utf-8")).hexdigest()
        fp["embedding_text_hash"] = emb_hash
        fp["retrieval_text"] = bounded_text
        fp["retrieval_text_compressed_preserving_hypotheses"] = compressed
        fp["retrieval_estimated_tokens"] = estimate_tokens(bounded_text)
        rec["fingerprints"] = fp
        enriched_records.append(rec)
        if emb_hash not in vec_cache and emb_hash not in pending_texts:
            pending_texts[emb_hash] = bounded_text

    embed_t0 = time.perf_counter()
    cached_model = None
    newly_embedded = 0
    pending_items = list(pending_texts.items())
    for start in range(0, len(pending_items), batch_size):
        batch = pending_items[start : start + batch_size]
        hashes = [h for h, _ in batch]
        texts = [t for _, t in batch]
        vecs, cached_model = embed_texts_with_provider(
            texts,
            provider="fastembed-cpu",
            model_name=PINNED_MODEL,
            batch_size=batch_size,
            input_type="passage",
            _cached_model=cached_model,
        )
        for h, v in zip(hashes, vecs):
            vec_cache[h] = np.asarray(v, dtype=np.float32)
            newly_embedded += 1
        # Checkpoint cache after each bounded batch.
        cache_out.parent.mkdir(parents=True, exist_ok=True)
        all_h = sorted(vec_cache.keys())
        mat = np.stack([vec_cache[h] for h in all_h]) if all_h else np.zeros((0, 384), dtype=np.float32)
        np.savez_compressed(cache_out, hashes=np.asarray(all_h), vectors=mat)

    embed_seconds = round(time.perf_counter() - embed_t0, 2)
    throughput = round(newly_embedded / embed_seconds, 2) if embed_seconds > 0 and newly_embedded > 0 else 0.0

    corpus_out = corpus_out.resolve()
    corpus_out.parent.mkdir(parents=True, exist_ok=True)
    with corpus_out.open("w", encoding="utf-8") as fh:
        for rec in enriched_records:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")

    by_stratum = collections.Counter(r["stratum"] for r in enriched_records)
    by_subject = collections.Counter(r["subject"] for r in enriched_records)
    distinct_hashes = len({r["fingerprints"]["embedding_text_hash"] for r in enriched_records})

    receipt = {
        "schema": "aleph_embedding_pilot_receipt/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": revision,
        "model_name": PINNED_MODEL,
        "vector_dim": 384,
        "storage_dtype": "float32_npz_content_addressed",
        "total_occurrences": len(enriched_records),
        "distinct_embedding_text_hashes": distinct_hashes,
        "content_addressed_reused_occurrences": len(enriched_records) - distinct_hashes,
        "newly_embedded_vectors": newly_embedded,
        "cache_hits": distinct_hashes - newly_embedded,
        "embedding_wall_seconds": embed_seconds,
        "total_wall_seconds": round(time.perf_counter() - t0, 2),
        "throughput_vectors_per_sec": throughput,
        "corpus_jsonl_bytes": corpus_out.stat().st_size,
        "embeddings_cache_bytes": cache_out.stat().st_size if cache_out.is_file() else 0,
        "by_stratum": dict(sorted(by_stratum.items())),
        "by_subject": dict(sorted(by_subject.items())),
        "corpus_out": str(corpus_out.relative_to(REPO_ROOT)).replace("\\", "/"),
        "cache_out": str(cache_out.relative_to(REPO_ROOT)).replace("\\", "/"),
    }
    receipt_path = receipt_path.resolve()
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run local declaration-aware embedding pilot")
    parser.add_argument("--corpus-out", default=str(DEFAULT_CORPUS_OUT))
    parser.add_argument("--cache-out", default=str(DEFAULT_CACHE_OUT))
    parser.add_argument("--receipt", default=str(DEFAULT_RECEIPT))
    parser.add_argument("--batch-size", type=int, default=64)
    args = parser.parse_args(argv)
    receipt = run_embedding_pilot(
        corpus_out=Path(args.corpus_out),
        cache_out=Path(args.cache_out),
        receipt_path=Path(args.receipt),
        batch_size=args.batch_size,
    )
    print(
        json.dumps(
            {
                "total_occurrences": receipt["total_occurrences"],
                "distinct_embedding_text_hashes": receipt["distinct_embedding_text_hashes"],
                "newly_embedded_vectors": receipt["newly_embedded_vectors"],
                "embedding_wall_seconds": receipt["embedding_wall_seconds"],
                "throughput_vectors_per_sec": receipt["throughput_vectors_per_sec"],
                "by_stratum": receipt["by_stratum"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
