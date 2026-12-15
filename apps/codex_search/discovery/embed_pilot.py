"""Declaration-aware local embedding pilot using BAAI/bge-small-en-v1.5 (384-d).

Fixes P0 and scalability issues:
1. Never promotes ``source_parser`` records to ``elaborated`` or ``verified``:
   all records carry the 6 independent typed verification fields via
   ``make_verification_fields``.
2. Binds vector cache identity to model, preprocessing version, input type, and
   retrieval text:
   ``vector_id = sha256(model_name | preprocessing_version | input_type | text)``.
3. Uses append-only content-addressed shard files (``embed_shards/shard_XXXXX.npz``
   + ``manifest.jsonl``) instead of rewriting the full cache on every batch,
   giving O(N) serialization instead of O(N^2 / B).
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
from apps.codex_search.discovery.host_verifier import make_verification_fields
from apps.codex_search.discovery.lean_extract import (
    _extract_docstring_above,
    _split_signature_and_body,
    compute_source_occurrence_id,
    parse_declarations_with_namespaces,
)
from apps.codex_search.pg_library.ingest import embed_texts_with_provider
from apps.codex_search.pg_library.library_reader import PINNED_MODEL
from fm.lean.Aleph.Education.build_aleph_dag import blank_noncode

REPO_ROOT = Path(__file__).resolve().parents[3]
PILOT_DECLS_PATH = REPO_ROOT / "apps" / "codex_search" / "state" / "aleph_declarations_pilot.jsonl"
INVENTORY_JSONL = REPO_ROOT / "apps" / "codex_search" / "state" / "lean_source_inventory.jsonl.gz"
DEFAULT_CORPUS_OUT = REPO_ROOT / "apps" / "codex_search" / "state" / "pilot_corpus.jsonl"
DEFAULT_SHARDS_DIR = REPO_ROOT / "apps" / "codex_search" / "state" / "embed_shards"
DEFAULT_RECEIPT = Path(__file__).resolve().parent / "receipts" / "embedding_pilot_receipt.json"

PREPROCESSING_VERSION = "decl_retrieval_v2"
PR1254_COMMIT = "aa129acdffe5ef221a889f12daa186d6a3e129ab"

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
    "fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean",
    "fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean",
    "fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean",
    "fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean",
    "fm/lean/Aleph/0.2.3.1.4.SixPredicates.lean",
    "fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean",
    "fm/lean/Aleph/0.2.3.1.6.Diagnostics.lean",
    "fm/lean/Aleph/0.4.1.11.3.GaugeCountermodels.lean",
    "fm/lean/Aleph/0.4.1.11.4.MCompatibleGauge.lean",
    "fm/lean/Aleph/0.4.1.13.0.CoveringDescent.lean",
    "fm/lean/Aleph/0.4.1.13.1.HigherCellOnset.lean",
    "fm/lean/Aleph/0.4.1.13.2.CertifiedHolonomy.lean",
    "fm/lean/Aleph/0.4.1.13.3.Gluing.lean",
    "fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean",
    "fm/lean/Aleph/0.6.4.0.0.RefineOrCreate.lean",
    "fm/lean/Aleph/0.6.4.0.1.PricedRefinement.lean",
    "fm/lean/Aleph/0.6.4.0.2.HandoffRetention.lean",
    "fm/lean/Aleph/0.6.4.1.0.WarrantMandate.lean",
    "fm/lean/Aleph/0.6.4.1.1.StoppingDisclosure.lean",
    "fm/lean/Aleph/0.6.4.2.0.Darkening.lean",
    "fm/lean/Aleph/0.6.4.2.1.LpBell.lean",
    "fm/lean/Aleph/0.6.4.2.2.CarrierTransport.lean",
    "fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean",
    "fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean",
    "fm/lean/Aleph/0.8.6.0.1.ReentryScopeFuel.lean",
    "fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean",
    "fm/lean/Aleph/0.8.6.0.3.AuthorityFirewall.lean",
    "fm/lean/Aleph/0.8.6.1.0.OperadicInterface.lean",
    "fm/lean/Aleph/0.8.6.1.1.ChannelsFrontier.lean",
    "fm/lean/Aleph/Education/AlephWords.lean",
)


def compute_vector_id(
    text: str,
    *,
    model_name: str = PINNED_MODEL,
    preprocessing_version: str = PREPROCESSING_VERSION,
    input_type: str = "passage",
) -> str:
    payload = f"{model_name}|{preprocessing_version}|{input_type}|{text}"
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def load_shard_cache(shards_dir: Path) -> tuple[dict[str, np.ndarray], int]:
    """Load all existing append-only shards and return ``(vector_id -> vector, next_shard_idx)``."""
    cache: dict[str, np.ndarray] = {}
    if not shards_dir.is_dir():
        return cache, 0
    shard_files = sorted(shards_dir.glob("shard_*.npz"))
    for sf in shard_files:
        npz = np.load(sf, allow_pickle=False)
        for vid, vec in zip(npz["vector_ids"].tolist(), npz["vectors"]):
            cache[str(vid)] = vec.astype(np.float32)
    return cache, len(shard_files)


def append_shard(
    shards_dir: Path,
    shard_idx: int,
    vector_ids: list[str],
    vectors: list[np.ndarray],
    *,
    model_name: str = PINNED_MODEL,
    preprocessing_version: str = PREPROCESSING_VERSION,
    input_type: str = "passage",
) -> Path:
    """Write one immutable append-only shard file and append one manifest entry."""
    shards_dir.mkdir(parents=True, exist_ok=True)
    shard_path = shards_dir / f"shard_{shard_idx:05d}.npz"
    mat = np.stack(vectors).astype(np.float32)
    np.savez_compressed(shard_path, vector_ids=np.asarray(vector_ids), vectors=mat)
    manifest_path = shards_dir / "manifest.jsonl"
    entry = {
        "shard_file": shard_path.name,
        "count": len(vector_ids),
        "model_name": model_name,
        "preprocessing_version": preprocessing_version,
        "input_type": input_type,
        "byte_size": shard_path.stat().st_size,
        "written_at_utc": datetime.now(timezone.utc).isoformat(),
    }
    with manifest_path.open("a", encoding="utf-8") as mf:
        mf.write(json.dumps(entry) + "\n")
    return shard_path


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
    git_blob: str = "worktree",
    limit: int = 20,
) -> list[dict[str, Any]]:
    abs_path = REPO_ROOT / rel_path
    if not abs_path.is_file():
        return []
    raw_text = abs_path.read_text(encoding="utf-8", errors="replace")
    raw_lines = raw_text.splitlines()
    blanked = blank_noncode(raw_text)
    decls = parse_declarations_with_namespaces(blanked)
    total_lines = len(raw_lines)
    out: list[dict[str, Any]] = []
    for idx, d in enumerate(decls[:limit]):
        name = d.get("name") or f"anonymous_{d['line']}"
        active_ns = d.get("active_namespace") or ""
        if active_ns and "." not in name:
            fqn = f"{active_ns}.{name}"
        elif "." not in name:
            fqn = f"{module_name}.{name}"
        else:
            fqn = name
        l_start = int(d["line"])
        l_end = (int(decls[idx + 1]["line"]) - 1) if idx + 1 < len(decls) else total_lines
        l_end = max(l_start, l_end)
        snippet = "\n".join(raw_lines[l_start - 1 : l_end])
        sig, body = _split_signature_and_body(snippet)
        doc = _extract_docstring_above(raw_lines, l_start)
        occ_id = compute_source_occurrence_id(git_blob, rel_path, l_start, l_end)
        rec: dict[str, Any] = {
            "occurrence_id": f"{rel_path}:{l_start}:{fqn}",
            "source_occurrence_id": occ_id,
            "fqn": fqn,
            "short_name": name,
            "module": module_name,
            "path": rel_path,
            "git_blob": git_blob,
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
        }
        rec.update(
            make_verification_fields(
                extraction_method="source_parser",
                elaboration_status="unknown",
                axiom_audit_status="unknown",
                source_binding_status="unbound",
                verification_receipt_id=None,
                admission_status="candidate",
            )
        )
        out.append(rec)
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
        rec: dict[str, Any] = {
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
        }
        rec.update(
            make_verification_fields(
                extraction_method="contract_yaml",
                elaboration_status="unknown",
                axiom_audit_status="unknown",
                source_binding_status="unbound",
                verification_receipt_id=None,
                admission_status="candidate",
            )
        )
        records.append(rec)
    return records


def _load_pr1254_llr_records() -> list[dict[str, Any]]:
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
        decls = parse_declarations_with_namespaces(blanked)
        total_lines = len(raw_lines)
        mod = "Aleph." + Path(rel).stem
        for idx, d in enumerate(decls):
            name = d.get("name") or f"anonymous_{d['line']}"
            active_ns = d.get("active_namespace") or ""
            fqn = f"{active_ns}.{name}" if active_ns and "." not in name else name
            l_start = int(d["line"])
            l_end = (int(decls[idx + 1]["line"]) - 1) if idx + 1 < len(decls) else total_lines
            snippet = "\n".join(raw_lines[l_start - 1 : max(l_start, l_end)])
            sig, body = _split_signature_and_body(snippet)
            doc = _extract_docstring_above(raw_lines, l_start)
            rec: dict[str, Any] = {
                "occurrence_id": f"{ref}:{rel}:{l_start}:{fqn}",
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
            }
            rec.update(
                make_verification_fields(
                    extraction_method="source_parser",
                    elaboration_status="unknown",
                    axiom_audit_status="unknown",
                    source_binding_status="unbound",
                    verification_receipt_id=None,
                    admission_status="candidate",
                )
            )
            records.append(rec)
    return records


def assemble_pilot_corpus(
    *,
    max_aleph_elab: int = 300,
    max_aleph_core_src: int = 250,
    max_per_math_subject: int = 45,
    max_donor: int = 120,
) -> list[dict[str, Any]]:
    corpus: list[dict[str, Any]] = []
    seen_occ: set[str] = set()

    def _add(rec: dict[str, Any]) -> None:
        occ = rec.get("occurrence_id") or f"{rec.get('module')}:{rec.get('fqn')}:{rec.get('extraction_method')}"
        if occ in seen_occ:
            return
        seen_occ.add(occ)
        rec["occurrence_id"] = occ
        corpus.append(rec)

    if PILOT_DECLS_PATH.is_file():
        elab_count = 0
        core_src_count = 0
        with PILOT_DECLS_PATH.open("r", encoding="utf-8") as fh:
            for line in fh:
                if not line.strip():
                    continue
                rec = json.loads(line)
                if rec.get("extraction_method") == "lean_environment" and elab_count < max_aleph_elab:
                    rec["subject"] = "Aleph"
                    rec["stratum"] = "aleph_elaborated"
                    rec["occurrence_id"] = f"elab:{rec['module']}:{rec['fqn']}"
                    _add(rec)
                    elab_count += 1
                elif rec.get("extraction_method") == "source_parser" and core_src_count < max_aleph_core_src:
                    path = rec.get("path") or ""
                    if any(path.startswith(pref) for pref in CORE_ALEPH_PREFIXES):
                        rec["subject"] = "Aleph"
                        rec["stratum"] = "aleph_core_closure"
                        rec["occurrence_id"] = f"{path}:{rec.get('line_start')}:{rec['fqn']}"
                        _add(rec)
                        core_src_count += 1

    # Discovery Lean modules stay source_parser unless bound to a real host VerificationReceipt.
    for rel, mod in (
        ("fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean", "Aleph.«0.2.3.1.2.ObservationalAdequacy»"),
        ("fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean", "Aleph.«0.8.1.0.8.PartitionAppendObstruction»"),
        ("fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean", "Aleph.«0.2.3.1.1.TransformationDescent»"),
    ):
        for r in _parse_file_declarations(rel, mod, "AlephDiscovery", "aleph_core_closure", limit=50):
            _add(r)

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
                blob = mod_rec.get("git_blob", "unknown")
                if pkg == "Math":
                    parts = path.split("/")
                    subj = parts[3] if len(parts) > 3 else "Other"
                    if subj in MATH_SUBJECTS and math_counts[subj] < max_per_math_subject:
                        parsed = _parse_file_declarations(
                            path,
                            mod_rec["module_name"],
                            f"Math.{subj}",
                            "math_representative",
                            git_blob=blob,
                            limit=12,
                        )
                        for r in parsed:
                            if math_counts[subj] >= max_per_math_subject:
                                break
                            _add(r)
                            math_counts[subj] += 1
                    elif subj == "PhaseKernels" and donor_count < max_donor:
                        parsed = _parse_file_declarations(
                            path,
                            mod_rec["module_name"],
                            "Math.PhaseKernels",
                            "verified_donor",
                            git_blob=blob,
                            limit=12,
                        )
                        for r in parsed:
                            if donor_count >= max_donor:
                                break
                            _add(r)
                            donor_count += 1
                elif pkg == "Sciences" and donor_count < max_donor:
                    parsed = _parse_file_declarations(
                        path,
                        mod_rec["module_name"],
                        "Sciences",
                        "verified_donor",
                        git_blob=blob,
                        limit=8,
                    )
                    for r in parsed:
                        if donor_count >= max_donor:
                            break
                        _add(r)
                        donor_count += 1

    for r in _load_pr1254_llr_records():
        _add(r)
    for r in _load_bqnf_records():
        _add(r)

    return corpus


def _compress_preserving_hypotheses(text: str, max_words: int = 320) -> tuple[str, bool]:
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
            stmt_line = " ".join(stmt_words[:140]) + " ... " + " ".join(stmt_words[-80:])
    rebuilt = "\n".join([*head, stmt_line, *tail]).strip()
    return rebuilt, True


def run_embedding_pilot(
    *,
    corpus_out: Path = DEFAULT_CORPUS_OUT,
    shards_dir: Path = DEFAULT_SHARDS_DIR,
    receipt_path: Path = DEFAULT_RECEIPT,
    batch_size: int = 64,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    revision = _git_head()
    raw_corpus = assemble_pilot_corpus()

    shards_dir = shards_dir.resolve()
    vec_cache, next_shard_idx = load_shard_cache(shards_dir)

    enriched_records: list[dict[str, Any]] = []
    pending_texts: dict[str, str] = {}

    for rec in raw_corpus:
        fp = compute_fingerprints(rec, repo="omega_codex", revision=revision)
        bounded_text, compressed = _compress_preserving_hypotheses(fp["retrieval_text"])
        emb_hash = hashlib.sha256(bounded_text.encode("utf-8")).hexdigest()
        vector_id = compute_vector_id(
            bounded_text,
            model_name=PINNED_MODEL,
            preprocessing_version=PREPROCESSING_VERSION,
            input_type="passage",
        )
        fp["embedding_text_hash"] = emb_hash
        fp["vector_id"] = vector_id
        fp["retrieval_text"] = bounded_text
        fp["retrieval_text_compressed_preserving_hypotheses"] = compressed
        fp["retrieval_estimated_tokens"] = estimate_tokens(bounded_text)
        rec["fingerprints"] = fp
        enriched_records.append(rec)
        if vector_id not in vec_cache and vector_id not in pending_texts:
            pending_texts[vector_id] = bounded_text

    embed_t0 = time.perf_counter()
    cached_model = None
    newly_embedded = 0
    shards_written = 0
    pending_items = list(pending_texts.items())
    for start in range(0, len(pending_items), batch_size):
        batch = pending_items[start : start + batch_size]
        vids = [vid for vid, _ in batch]
        texts = [t for _, t in batch]
        vecs, cached_model = embed_texts_with_provider(
            texts,
            provider="fastembed-cpu",
            model_name=PINNED_MODEL,
            batch_size=batch_size,
            input_type="passage",
            _cached_model=cached_model,
        )
        arr_vecs = [np.asarray(v, dtype=np.float32) for v in vecs]
        for vid, arr in zip(vids, arr_vecs):
            vec_cache[vid] = arr
            newly_embedded += 1
        append_shard(
            shards_dir,
            next_shard_idx,
            vids,
            arr_vecs,
            model_name=PINNED_MODEL,
            preprocessing_version=PREPROCESSING_VERSION,
            input_type="passage",
        )
        next_shard_idx += 1
        shards_written += 1

    embed_seconds = round(time.perf_counter() - embed_t0, 2)
    throughput = round(newly_embedded / embed_seconds, 2) if embed_seconds > 0 and newly_embedded > 0 else 0.0

    corpus_out = corpus_out.resolve()
    corpus_out.parent.mkdir(parents=True, exist_ok=True)
    with corpus_out.open("w", encoding="utf-8") as fh:
        for rec in enriched_records:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")

    by_stratum = collections.Counter(r["stratum"] for r in enriched_records)
    by_subject = collections.Counter(r["subject"] for r in enriched_records)
    by_admission = collections.Counter(r.get("admission_status", "candidate") for r in enriched_records)
    by_method = collections.Counter(r.get("extraction_method", "source_parser") for r in enriched_records)
    distinct_vids = len({r["fingerprints"]["vector_id"] for r in enriched_records})
    shards_bytes = sum(p.stat().st_size for p in shards_dir.glob("shard_*.npz")) if shards_dir.is_dir() else 0

    receipt = {
        "schema": "aleph_embedding_pilot_receipt/v2",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": revision,
        "model_name": PINNED_MODEL,
        "preprocessing_version": PREPROCESSING_VERSION,
        "input_type": "passage",
        "vector_dim": 384,
        "storage_dtype": "float32_append_only_npz_shards",
        "total_occurrences": len(enriched_records),
        "distinct_vector_ids": distinct_vids,
        "content_addressed_reused_occurrences": len(enriched_records) - distinct_vids,
        "newly_embedded_vectors": newly_embedded,
        "cache_hits": distinct_vids - newly_embedded,
        "shards_written_this_run": shards_written,
        "total_shards_on_disk": next_shard_idx,
        "embedding_wall_seconds": embed_seconds,
        "total_wall_seconds": round(time.perf_counter() - t0, 2),
        "throughput_vectors_per_sec": throughput,
        "corpus_jsonl_bytes": corpus_out.stat().st_size,
        "embeddings_shards_total_bytes": shards_bytes,
        "by_stratum": dict(sorted(by_stratum.items())),
        "by_subject": dict(sorted(by_subject.items())),
        "by_extraction_method": dict(sorted(by_method.items())),
        "by_admission_status": dict(sorted(by_admission.items())),
        "corpus_out": str(corpus_out.relative_to(REPO_ROOT)).replace("\\", "/"),
        "shards_dir": str(shards_dir.relative_to(REPO_ROOT)).replace("\\", "/"),
    }
    receipt_path = receipt_path.resolve()
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run local declaration-aware embedding pilot")
    parser.add_argument("--corpus-out", default=str(DEFAULT_CORPUS_OUT))
    parser.add_argument("--shards-dir", default=str(DEFAULT_SHARDS_DIR))
    parser.add_argument("--receipt", default=str(DEFAULT_RECEIPT))
    parser.add_argument("--batch-size", type=int, default=64)
    args = parser.parse_args(argv)
    receipt = run_embedding_pilot(
        corpus_out=Path(args.corpus_out),
        shards_dir=Path(args.shards_dir),
        receipt_path=Path(args.receipt),
        batch_size=args.batch_size,
    )
    print(
        json.dumps(
            {
                "total_occurrences": receipt["total_occurrences"],
                "distinct_vector_ids": receipt["distinct_vector_ids"],
                "newly_embedded_vectors": receipt["newly_embedded_vectors"],
                "shards_written_this_run": receipt["shards_written_this_run"],
                "by_extraction_method": receipt["by_extraction_method"],
                "by_admission_status": receipt["by_admission_status"],
                "embedding_wall_seconds": receipt["embedding_wall_seconds"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
