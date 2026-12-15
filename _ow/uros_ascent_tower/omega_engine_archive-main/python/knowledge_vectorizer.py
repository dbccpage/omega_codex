"""
--- yaml
title: Knowledge Vectorizer
file_name: knowledge_vectorizer.py
file_location: ~/anomalon/anomalon_kernel/application/services/
status: Active
invariance_level: Tier 1 (Tools)
substrate: Python / Ollama
---

KNOWLEDGE VECTORIZER (Phase 1)
===============================

Reads parsed JSONL files from .intelligence/.knowledge/.external_knowledge/
and embeds each chunk via the SovereignEmbedder (Ollama, nomic-embed-text 768d).

Produces a JSONL vector index at:
    .intelligence/.knowledge/external_knowledge_vectors.jsonl

Each entry contains the original metadata plus the embedding vector,
ready for cosine-similarity retrieval at inference time.

Design rules:
  - Uses the same SovereignEmbedder as memory_bridge.py (nomic-embed-text).
  - Single embedding model per index (no dimension mixing).
  - Domain filtering: can target math/physics only or all domains.
  - Incremental: skips entries whose uid already exists in the output.
  - JSONL append (not JSON blob) for streaming writes.

Usage:
  python -m anomalon_kernel.application.services.knowledge_vectorizer
  python -m anomalon_kernel.application.services.knowledge_vectorizer --domains mathematics physics.quantum_mechanics
  python -m anomalon_kernel.application.services.knowledge_vectorizer --dry-run
"""

from __future__ import annotations

import argparse
import json
import logging
import sys
import time
from pathlib import Path
from typing import Any

logger = logging.getLogger(__name__)


# ── Path Resolution ──────────────────────────────────────────────

def _kernel_root() -> Path:
    p = Path(__file__).resolve().parent
    while p.name != "anomalon_kernel" and p != p.parent:
        p = p.parent
    return p


KERNEL_ROOT = _kernel_root()
EXTERNAL_KNOWLEDGE_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge" / ".external_knowledge"
OUTPUT_PATH = KERNEL_ROOT / ".intelligence" / ".knowledge" / "external_knowledge_vectors.jsonl"
OLLAMA_BASE_URL = "http://localhost:11434"
EMBEDDING_MODEL = "nomic-embed-text"  # 768d — matches memory_bridge.py


# ── Ollama Embedder (Standalone, no singleton import) ────────────

def embed_text(text: str, model: str = EMBEDDING_MODEL) -> list[float] | None:
    """Embed a single text string via Ollama. Returns None on failure."""
    import requests

    if not text or not text.strip():
        return None

    try:
        response = requests.post(
            f"{OLLAMA_BASE_URL}/api/embeddings",
            json={"model": model, "prompt": text},
            timeout=30,
        )
        if response.status_code != 200:
            logger.warning(f"Ollama API error {response.status_code}: {response.text[:100]}")
            return None

        embedding = response.json().get("embedding")
        if not embedding:
            logger.warning("Ollama response missing 'embedding' field")
            return None

        return embedding

    except Exception as e:
        logger.warning(f"Embedding failed: {e}")
        return None


# ── Load Existing UIDs (Incremental Support) ─────────────────────

def load_existing_uids(output_path: Path) -> set[str]:
    """Load UIDs already in the output file to skip re-embedding."""
    uids: set[str] = set()
    if not output_path.exists():
        return uids

    with open(output_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                entry = json.loads(line)
                uid = entry.get("uid")
                if uid:
                    uids.add(uid)
            except json.JSONDecodeError:
                continue

    return uids


# ── Core Pipeline ────────────────────────────────────────────────

def run_vectorizer(
    domains: list[str] | None = None,
    dry_run: bool = False,
    verbose: bool = True,
    batch_size: int = 1,
) -> dict[str, Any]:
    """Read external knowledge JSONL, embed each chunk, write vector JSONL.

    Args:
        domains: If provided, only process entries matching these domain prefixes.
                 e.g. ["mathematics", "physics"] matches "mathematics" and "physics.quantum_mechanics".
        dry_run: Preview without writing or calling Ollama.
        verbose: Print per-entry progress.
        batch_size: Reserved for future async batching. Currently sequential.

    Returns:
        Summary statistics dict.
    """
    if not EXTERNAL_KNOWLEDGE_DIR.is_dir():
        print(f"[ERROR] External knowledge directory not found: {EXTERNAL_KNOWLEDGE_DIR}")
        return {"error": "dir_missing"}

    # Collect all JSONL source files
    source_files = sorted(EXTERNAL_KNOWLEDGE_DIR.glob("ext_*.jsonl"))
    if not source_files:
        print("[WARN] No ext_*.jsonl files found in external knowledge directory.")
        return {"error": "no_source_files"}

    # Load existing UIDs for incremental mode
    existing_uids = load_existing_uids(OUTPUT_PATH) if not dry_run else set()

    stats: dict[str, Any] = {
        "source_files": len(source_files),
        "entries_read": 0,
        "entries_skipped_domain": 0,
        "entries_skipped_existing": 0,
        "entries_embedded": 0,
        "entries_failed": 0,
        "domains_processed": {},
        "dimension": None,
        "elapsed_seconds": 0.0,
    }

    t0 = time.time()
    entries_to_write: list[dict] = []

    for source_file in source_files:
        with open(source_file, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue

                try:
                    entry = json.loads(line)
                except json.JSONDecodeError:
                    stats["entries_failed"] += 1
                    continue

                stats["entries_read"] += 1
                uid = entry.get("uid", "")
                domain = entry.get("domain", "general")
                content = entry.get("content", "")

                # Domain filter
                if domains:
                    if not any(domain.startswith(d) for d in domains):
                        stats["entries_skipped_domain"] += 1
                        continue

                # Incremental: skip already-embedded
                if uid in existing_uids:
                    stats["entries_skipped_existing"] += 1
                    continue

                if dry_run:
                    stats["entries_embedded"] += 1
                    stats["domains_processed"][domain] = stats["domains_processed"].get(domain, 0) + 1
                    if verbose:
                        print(f"  [DRY] {uid}  domain={domain}  chars={len(content)}")
                    continue

                # Embed
                embedding = embed_text(content)
                if embedding is None:
                    stats["entries_failed"] += 1
                    if verbose:
                        print(f"  [FAIL] {uid}  domain={domain}")
                    continue

                if stats["dimension"] is None:
                    stats["dimension"] = len(embedding)

                # Build vector entry
                vector_entry = {
                    "uid": uid,
                    "domain": domain,
                    "source_file": entry.get("source_file", ""),
                    "chunk_index": entry.get("chunk_index", 0),
                    "total_chunks": entry.get("total_chunks", 1),
                    "content": content,
                    "char_count": len(content),
                    "embedding": embedding,
                    "embedding_model": EMBEDDING_MODEL,
                    "embedding_dim": len(embedding),
                }
                entries_to_write.append(vector_entry)
                stats["entries_embedded"] += 1
                stats["domains_processed"][domain] = stats["domains_processed"].get(domain, 0) + 1

                if verbose and stats["entries_embedded"] % 10 == 0:
                    print(f"  [{stats['entries_embedded']}] {uid}  domain={domain}  dim={len(embedding)}")

    # Write output
    if entries_to_write and not dry_run:
        OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
        with open(OUTPUT_PATH, "a", encoding="utf-8") as f:
            for ve in entries_to_write:
                f.write(json.dumps(ve, ensure_ascii=False) + "\n")

    stats["elapsed_seconds"] = round(time.time() - t0, 2)

    # Summary
    print(f"\n{'='*60}")
    print("[KnowledgeVectorizer] SUMMARY")
    print(f"  Source files:      {stats['source_files']}")
    print(f"  Entries read:      {stats['entries_read']}")
    print(f"  Skipped (domain):  {stats['entries_skipped_domain']}")
    print(f"  Skipped (exists):  {stats['entries_skipped_existing']}")
    print(f"  Embedded:          {stats['entries_embedded']}")
    print(f"  Failed:            {stats['entries_failed']}")
    print(f"  Dimension:         {stats['dimension']}")
    print(f"  Elapsed:           {stats['elapsed_seconds']}s")
    print(f"  Output:            {OUTPUT_PATH}")
    if stats["domains_processed"]:
        print(f"  Domains:")
        for d, c in sorted(stats["domains_processed"].items()):
            print(f"    {d}: {c} entries")
    print(f"{'='*60}")

    return stats


# ── Retrieval Function ───────────────────────────────────────────

def query_knowledge(
    query_text: str,
    top_k: int = 5,
    threshold: float = 0.60,
    domains: list[str] | None = None,
) -> list[dict[str, Any]]:
    """Query the external knowledge vector index for similar content.

    Args:
        query_text: The question or intent to search for.
        top_k: Maximum number of results.
        threshold: Minimum cosine similarity (0.0 to 1.0).
        domains: If provided, only search within these domain prefixes.

    Returns:
        List of dicts with keys: uid, domain, content, similarity, source_file.
    """
    from anomalon_kernel.application.services.memory_bridge import cosine_similarity

    if not OUTPUT_PATH.exists():
        logger.warning("External knowledge vector index not found. Run vectorizer first.")
        return []

    # Embed query
    query_vec = embed_text(query_text)
    if query_vec is None:
        logger.warning("Failed to embed query text.")
        return []

    results: list[tuple[dict, float]] = []

    with open(OUTPUT_PATH, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                entry = json.loads(line)
            except json.JSONDecodeError:
                continue

            # Domain filter
            if domains:
                entry_domain = entry.get("domain", "")
                if not any(entry_domain.startswith(d) for d in domains):
                    continue

            entry_vec = entry.get("embedding")
            if not entry_vec or len(entry_vec) != len(query_vec):
                continue

            sim = cosine_similarity(query_vec, entry_vec)
            if sim >= threshold:
                results.append((entry, sim))

    results.sort(key=lambda x: x[1], reverse=True)

    return [
        {
            "uid": e.get("uid"),
            "domain": e.get("domain"),
            "content": e.get("content", "")[:500],
            "similarity": round(sim, 4),
            "source_file": e.get("source_file", ""),
        }
        for e, sim in results[:top_k]
    ]


# ── CLI ──────────────────────────────────────────────────────────

def main():
    ap = argparse.ArgumentParser(
        description="Knowledge Vectorizer — embed external knowledge for RAG retrieval",
    )
    ap.add_argument(
        "--domains", "-d",
        nargs="*",
        default=None,
        help="Only embed entries matching these domain prefixes (e.g. mathematics physics)",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="Preview what would be embedded without calling Ollama",
    )
    ap.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress per-entry output",
    )
    ap.add_argument(
        "--query", "-q",
        default=None,
        help="Query the vector index instead of building it",
    )
    ap.add_argument(
        "--top-k", "-k",
        type=int,
        default=5,
        help="Number of results for --query mode (default: 5)",
    )
    args = ap.parse_args()

    if args.query:
        results = query_knowledge(args.query, top_k=args.top_k, domains=args.domains)
        if not results:
            print("No results found.")
        for i, r in enumerate(results, 1):
            print(f"\n--- Result {i} (sim={r['similarity']}) [{r['domain']}] ---")
            print(f"Source: {r['source_file']}")
            print(r["content"])
        return

    run_vectorizer(
        domains=args.domains,
        dry_run=args.dry_run,
        verbose=not args.quiet,
    )


if __name__ == "__main__":
    main()
